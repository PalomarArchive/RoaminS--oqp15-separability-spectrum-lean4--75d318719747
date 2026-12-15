module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.OrbitFailure

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitWeight
open RankTwo PurityContact Filter Topology

theorem basis_compact : CompactSpace Basis2 := by
  apply isCompact_iff_compactSpace.mp
  let S : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall (0:ℂ) 1
  have hs : IsCompact S :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  apply hs.of_isClosed_subset
  · have he : (↑(unitaryGroup (Fin 2) ℂ) : Set (Matrix (Fin 2) (Fin 2) ℂ)) =
        {U | U * star U = 1} := Set.ext fun _ => mem_unitaryGroup_iff
    rw [he]
    exact isClosed_eq (continuous_id.mul continuous_id.star) continuous_const
  intro U hu i _ j _
  rw [Metric.mem_closedBall,dist_zero_right]
  have hi := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M i i).re)
    (mem_unitaryGroup_iff.mp hu)
  simp only [Matrix.mul_apply,Matrix.star_apply,Complex.star_def,Complex.mul_conj,
    Complex.re_sum,Complex.ofReal_re,Complex.normSq_eq_norm_sq,one_apply_eq,Complex.one_re] at hi
  have hj := Finset.single_le_sum (s:=Finset.univ) (f:=fun k => ‖U i k‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  nlinarith

noncomputable def C₀ := (Real.sqrt 2)⁻¹
theorem pos : 0 < C₀ := by unfold C₀; positivity
theorem half : C₀^2=1/2 := by rw [C₀,inv_pow,Real.sq_sqrt (by norm_num)]; norm_num

noncomputable def reserve (x : V) (C : ℝ) :=
  C^2-(1-tailMass x)*tailMass x-C*(1-tailMass x)/2

theorem reserve_pos (x : V) : 0 < reserve x C₀ := by
  simpa only [add_zero,reserve] using compatible (u:=1-tailMass x) (v:=0) pos half
    (by ring : 1-tailMass x+0=1-tailMass x)

noncomputable def price (x : V) (p : ℝ × Basis2) :=
  high p.1 x (p.2.val 0) (p.2.val 1)/p.1

theorem price_at {x y : V} (h : Contact x y) (ha : Aligned x y) (U : Basis2) :
    ContinuousAt (price x) (C₀,U) := by
  have hu (i : Fin 2) : Continuous (fun p : ℝ × Basis2 => cost x (p.2.val i)) :=
    (continuous_cost x).comp ((row_cts i).comp continuous_snd)
  have hv (i : Fin 2) : Continuous (fun p : ℝ × Basis2 => link x (p.2.val i)) :=
    (link_continuous x).comp ((row_cts i).comp continuous_snd)
  have ht (i : Fin 2) : ContinuousAt (fun p : ℝ × Basis2 => theta p.1 x (p.2.val i)) (C₀,U) := by
    have hh : Inputs C₀ (tailMass x) (cost x (U.val i))
        (1-tailMass x-cost x (U.val i)) (link x (U.val i)) := by
      fin_cases i
      · exact inputs pos h ha (reserve_pos x) U
      · obtain ⟨B,h₀,_⟩ := swap_basis U
        have hb := inputs pos h ha (reserve_pos x) B
        rw [h₀] at hb
        exact hb
    have hi := hu i
    have hj := hv i
    unfold theta θ clipped
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · exact (mul_pos (by norm_num : (0:ℝ)<2) (mul_pos pos hh.H)).ne'
  unfold price high
  exact ((continuousAt_const.add ((hu 1).continuousAt.mul (ht 0))).add
    ((hu 0).continuousAt.mul (ht 1))).div continuous_fst.continuousAt pos.ne'

end OrbitWeight
end OpenQuantumProblem15
