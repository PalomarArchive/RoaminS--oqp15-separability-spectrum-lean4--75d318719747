module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.RankTwoDuality
public import OQP15.Uniform
public import OQP15.KondraLimit

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace RankTwo
open PurityContact

abbrev Unitaries := {U : Mat // U * star U = 1}
abbrev Density := {R : Mat // IsDensityMatrix R}

theorem compact_units : CompactSpace Unitaries := by
  refine isCompact_iff_compactSpace.mp (show IsCompact {U : Mat | U * star U = 1} from ?_)
  apply (compact_box (n:=3) (m:=3)).of_isClosed_subset
  · exact isClosed_eq (continuous_id.mul continuous_id.star) continuous_const
  intro U hu i _ j _
  change U * star U = 1 at hu
  rw [Metric.mem_closedBall,dist_zero_right]
  have hi := congrArg (fun M : Mat => (M i i).re) hu
  simp only [Matrix.mul_apply,Matrix.star_apply,Complex.star_def,Complex.mul_conj,
    Complex.re_sum,Complex.ofReal_re,Complex.normSq_eq_norm_sq,one_apply_eq,Complex.one_re] at hi
  have hj := Finset.single_le_sum (s:=Finset.univ) (f:=fun k => ‖U i k‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  nlinarith

theorem compact_density : CompactSpace Density :=
  isCompact_iff_compactSpace.mp (compact_box.of_isClosed_subset closed_density
    (fun _ h => density_box h))

theorem dist_positive {X Y : Density} (hne : X ≠ Y) :
    0 < ((X.val-Y.val)*(X.val-Y.val)).trace.re := by
  rw [Bridge.re_trace_mul_self (X.property.1.isHermitian.sub Y.property.1.isHermitian)]
  have he : X.val-Y.val ≠ 0 := sub_ne_zero.mpr (fun h => hne (Subtype.ext h))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
  apply Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact ⟨i,Finset.mem_univ _,Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨j,Finset.mem_univ _,sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hj)⟩⟩

theorem uniform_radius (X : Density) (V : Set Density) (ho : IsOpen V) (hx : X ∈ V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Y : Density,
      ((Y.val-X.val)*(Y.val-X.val)).trace.re < δ^2 → Y ∈ V := by
  let _ := compact_density
  let f (Y : Density) := ((Y.val-X.val)*(Y.val-X.val)).trace.re
  have hc : Continuous f := Complex.continuous_re.comp (cont_trace.comp
    ((continuous_subtype_val.sub continuous_const).mul (continuous_subtype_val.sub continuous_const)))
  by_cases hn : Vᶜ.Nonempty
  · obtain ⟨Y,hy,hmin⟩ := ho.isClosed_compl.isCompact.exists_isMinOn hn hc.continuousOn
    have hp : 0 < f Y := dist_positive (fun he => hy (he.symm ▸ hx))
    refine ⟨Real.sqrt (f Y),Real.sqrt_pos.mpr hp,fun Z hz => ?_⟩
    rw [Real.sq_sqrt hp.le] at hz
    by_contra he
    exact hz.not_ge (hmin (show Z ∈ Vᶜ from he))
  · exact ⟨1,one_pos,fun Y _ => Classical.byContradiction fun he => hn ⟨Y,he⟩⟩

def Rel (X : Density) : Prop :=
  X ∈ interior {R : Density | IsPPT R.val → IsSeparable R.val}

def Spectral (X : Mat) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ R : Mat, IsDensityMatrix R → IsAbsolutelyPPT R →
    (∃ U ∈ Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ,
      ((U * R * star U - X)*(U * R * star U - X)).trace.re < δ^2) →
    IsAbsolutelySeparable R

theorem spectral_of_relative (X : Density)
    (h : ∀ U : Mat, ∀ hU : U ∈ Matrix.unitaryGroup _ ℂ,
      Rel ⟨U * X.val * star U,Bridge.isDensityMatrix_conj X.property hU⟩) :
    Spectral X.val := by
  let _ := compact_units
  have hu (U : Unitaries) : U.val ∈ Matrix.unitaryGroup _ ℂ := mem_unitaryGroup_iff.mpr U.property
  let g (p : Density × Unitaries) : Density :=
    ⟨p.2.val * p.1.val * star p.2.val,Bridge.isDensityMatrix_conj p.1.property (hu p.2)⟩
  have cg : Continuous g := by
    apply Continuous.subtype_mk
    exact ((continuous_subtype_val.comp continuous_snd).mul
      (continuous_subtype_val.comp continuous_fst)).mul (continuous_subtype_val.comp continuous_snd).star
  obtain ⟨V,ho,hx,hV⟩ := uniform_orbit (fun R : Density => R.val)
    (fun U : Unitaries => U.val) hu (fun A hA => ⟨⟨A,mem_unitaryGroup_iff.mp hA⟩,rfl⟩) X
    (fun U => interior_maximal (Set.preimage_mono (f:=g) interior_subset)
      (isOpen_interior.preimage cg) (show g (X,U) ∈ _ from h U.val (hu U)))
  obtain ⟨δ,hp,hd⟩ := uniform_radius X V ho hx
  refine ⟨δ,hp,fun R hr ha ht => ?_⟩
  obtain ⟨U,hU,hs⟩ := ht
  let Y : Density := ⟨_,Bridge.isDensityMatrix_conj hr hU⟩
  have hy := hV Y (hd Y hs) (rotation ha hU)
  intro A hA
  have hu' : star U ∈ Matrix.unitaryGroup _ ℂ := by
    rw [mem_unitaryGroup_iff,star_star]
    exact mem_unitaryGroup_iff'.mp hU
  have he := hy (A * star U) (Submonoid.mul_mem _ hA hu')
  change IsSeparable (A * star U * (U * R * star U) * star (A * star U)) at he
  rw [star_mul,star_star,← Matrix.mul_assoc (A * star U) (U * R),← Matrix.mul_assoc (A * star U) U,
    Matrix.mul_assoc A (star U) U,mem_unitaryGroup_iff'.mp hU,mul_one,Matrix.mul_assoc _ (star U),
    ← Matrix.mul_assoc (star U),mem_unitaryGroup_iff'.mp hU,one_mul] at he
  exact he

end RankTwo
end OpenQuantumProblem15
