module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.ProductDirection

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Maximal
open PurityContact Compress Filter Topology
variable {n m : ℕ}

def standard (i : Fin n) (j : Fin m) : Set (State n m × State n m) :=
  {p | IsProductPositive p.2 ∧ Peaked p.2 i j ∧ p.2 (i,j) (i,j) = 1 ∧
    IsAbsolutelyPPT p.1 ∧ (p.2*p.1).trace.re < 0}

theorem standard_closure {i : Fin n} {j : Fin m} {R : State n m}
    (h : (R,axisProjector i j) ∈ closure (positioned i j)) :
    (R,axisProjector i j) ∈ closure (standard i j) := by
  let c (p : State n m × State n m) := (p.2 (i,j) (i,j)).re
  let f (p : State n m × State n m) := (p.1,(max (1/2:ℝ) (c p))⁻¹ • p.2)
  have hc : Continuous c := Complex.continuous_re.comp (continuous_snd.matrix_elem _ _)
  have hf : Continuous f := continuous_fst.prodMk
    (((continuous_const.max hc).inv₀ (fun p => (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2)
      (le_max_left _ (c p))).ne')).smul continuous_snd)
  have he : c (R,axisProjector i j) = 1 := by simp [c,axisProjector,vecMulVec_apply]
  have hg : f (R,axisProjector i j) = (R,axisProjector i j) := by
    unfold f
    rw [he,max_eq_right (by norm_num : (1/2:ℝ) ≤ 1),inv_one,one_smul]
  have ho : IsOpen {p | (1/2:ℝ) < c p} := isOpen_lt continuous_const hc
  have hh : (R,axisProjector i j) ∈ closure ({p | (1/2:ℝ) < c p} ∩ positioned i j) :=
    ho.inter_closure ⟨by change 1/2 < c _; rw [he]; norm_num,h⟩
  rw [← hg]
  refine (show closure ({p | (1/2:ℝ) < c p} ∩ positioned i j) ⊆
      f ⁻¹' closure (standard i j) from ?_) hh
  refine closure_minimal ?_ (isClosed_closure.preimage hf)
  rintro ⟨A,W⟩ ⟨ht,⟨_,ha,hw,_,hn⟩,hp⟩
  change 1/2 < c (A,W) at ht
  have hu : 0 < c (A,W) := by linarith
  have hr := inv_pos.mpr hu
  have hs : W (i,j) (i,j) = (c (A,W):ℂ) := by
    have him := congrArg Complex.im (hw.1.apply (i,j) (i,j))
    simp only [Complex.star_def,Complex.conj_im] at him
    exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)
  apply subset_closure
  change (A,(max (1/2:ℝ) (c (A,W)))⁻¹ • W) ∈ standard i j
  rw [max_eq_right ht.le]
  let d := (c (A,W))⁻¹
  have hm (x y) : (L (d • W) x y x y).re = d * (L W x y x y).re := by
    rw [L,smul_mulVec,dotProduct_smul,Complex.real_smul,Complex.re_ofReal_mul]
    rfl
  refine ⟨⟨hw.1.smul (show IsSelfAdjoint d from star_trivial _),?_⟩,?_,?_,ha,?_⟩
  · intro x y
    change 0 ≤ (L (d • W) x y x y).re
    rw [hm]
    exact mul_nonneg hr.le (hw.2 _ _)
  · intro x y hx hy
    change (L (d • W) x y x y).re ≤ ((d • W) (i,j) (i,j)).re
    rw [hm,Matrix.smul_apply,Complex.real_smul,Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left (hp _ _ hx hy) hr.le
  · change (d • W) (i,j) (i,j) = 1
    rw [Matrix.smul_apply,Complex.real_smul,hs,← Complex.ofReal_mul,show d * c (A,W) = 1
      from inv_mul_cancel₀ hu.ne',Complex.ofReal_one]
  · change ((d • W)*A).trace.re < 0
    rw [Matrix.smul_mul,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
    exact mul_neg_of_pos_of_neg hr hn

end Maximal
end OpenQuantumProblem15
