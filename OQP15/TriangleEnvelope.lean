module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.Bernstein
public import OQP15.Frobenius

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Triangle

theorem abs_bary (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ht : x+y+z=1) : ∑ i, |bary x y z i| ≤ 3 := by
  have hh (i : Idx) : |bary x y z i| ≤
      x*|contactCornerW5 i|+y*|contactCornerV7 i|+z*|contactCornerV8 i| := by
    unfold bary
    apply (abs_add_le _ _).trans
    have hu := abs_add_le (x*contactCornerW5 i) (y*contactCornerV7 i)
    simp only [abs_mul,abs_of_nonneg hx,abs_of_nonneg hy,abs_of_nonneg hz] at hu ⊢
    linarith only [hu]
  apply (Finset.sum_le_sum fun i _ => hh i).trans
  norm_num [Finset.sum_add_distrib,← Finset.mul_sum,Fintype.sum_prod_type,Fin.sum_univ_succ,
    contactCornerW5,contactCornerV7,contactCornerV8]
  linarith

theorem envelope (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ht : x+y+z=1) (w : Idx → ℝ) (hs : ∑ i, w i = 1)
    (hn : ∀ i, |w i - bary x y z i| ≤ 1/100000)
    (U : Matrix Idx Idx ℂ) (hu : U ∈ Matrix.unitaryGroup _ ℂ)
    (hb : IsProductPositive (U * diagonal (fun i => (w i : ℂ)) * star U)) :
    0 ≤ 1 - ∑ i, w i ^ 2 ∧ 1 - ∑ i, w i ^ 2 ≤ err x y z ∧ err x y z < 332/10000 := by
  have hf := bp_frobenius_sq_le_trace_sq _ hb
  rw [Bridge.trace_conj_mul_conj hu,trace_mul_cycle,(mem_unitaryGroup_iff').mp hu,
    Matrix.one_mul,diagonal_mul_diagonal] at hf
  simp [Matrix.trace,Complex.re_sum,← pow_two,← Complex.ofReal_pow,hs] at hf
  refine ⟨sub_nonneg.mpr hf,?_,by linarith [margin4 x y z hx hy hz ht]⟩
  have h (i : Idx) : bary x y z i ^ 2 ≤ w i ^ 2 + 2/100000 * |bary x y z i| := by
    have ha := mul_le_mul_of_nonneg_right (hn i) (abs_nonneg (bary x y z i))
    rw [← abs_mul] at ha
    nlinarith only [(neg_le_abs _).trans ha,sq_nonneg (w i - bary x y z i)]
  have he := Finset.sum_le_sum (s:=Finset.univ) fun i _ => h i
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at he
  unfold err
  linarith only [he,abs_bary x y z hx hy hz ht]

end Triangle
end OpenQuantumProblem15
