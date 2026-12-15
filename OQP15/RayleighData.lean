module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.KondraLimit

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Kondra
open PurityContact
variable {n m : ℕ}

def Test (R : State n m) (t : ℝ) :=
  ∀ v w : Vec n m, star v ⬝ᵥ v = 1 → star w ⬝ᵥ w = 1 →
    (star v ⬝ᵥ R.mulVec v).re ≤ t * (star w ⬝ᵥ R.mulVec w).re

theorem col_pair (U R : State n m) (i : Fin n × Fin m) :
    star (fun j => U j i) ⬝ᵥ R.mulVec (fun j => U j i) = (Uᴴ*R*U) i i := by
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply,conjTranspose_apply,Matrix.mulVec,dotProduct,Pi.star_apply]

theorem test_diagonal {R : State n m} {t : ℝ} (hr : IsDensityMatrix R) (hx : Test R t) :
    ∃ (U : State n m) (d : Fin n × Fin m → ℝ) (b : ℝ),
      U ∈ unitaryGroup _ ℂ ∧ R = U * diagonal (fun i => (d i:ℂ)) * star U ∧ 0 < b ∧
      (∀ i, b ≤ d i ∧ d i ≤ t*b) ∧ (∑ i, d i) = 1 ∧ (R*R).trace.re = ∑ i, d i^2 := by
  obtain ⟨U,d,hu,he⟩ := GurvitsBarnum.Contr.exists_cdiag_of_isHermitian hr.1.isHermitian
  let D := diagonal (fun i => (d i:ℂ))
  have hU : U ∈ Matrix.unitaryGroup _ ℂ := mem_unitaryGroup_iff'.mpr hu
  change R = U * D * star U at he
  have hc : Uᴴ * R * U = D := by
    rw [he,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,
      Matrix.mul_assoc,mem_unitaryGroup_iff'.mp hU,Matrix.mul_one]
  have hpos (i) : 0 ≤ d i := by
    have hh := hr.1.conjTranspose_mul_mul_same U
    rw [hc] at hh
    simpa [D] using (Complex.nonneg_iff.mp (hh.diag_nonneg (i:=i))).1
  have ht := hr.2
  rw [he,trace_mul_cycle,mem_unitaryGroup_iff'.mp hU,one_mul] at ht
  have hs : ∑ i, d i = 1 := by simpa [D,Complex.re_sum] using congrArg Complex.re ht
  have hex : ∃ i, d i ≠ 0 := by
    by_contra! h
    simp [h] at hs
  obtain ⟨k,hk⟩ := hex
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ d ⟨k,Finset.mem_univ _⟩
  have hv (i) : star (fun a => U a i) ⬝ᵥ (fun a => U a i) = 1 := by
    have hh := col_pair U 1 i
    rwa [one_mulVec,mul_one,hu,one_apply_eq] at hh
  have hb (i) : d i ≤ t*d j := by
    have hh := hx _ _ (hv i) (hv j)
    rw [col_pair,col_pair,hc] at hh
    simpa [D] using hh
  have hp : 0 < d j := by
    refine (hpos j).lt_of_ne (fun h => ?_)
    have hh := hb k
    rw [← h,mul_zero] at hh
    exact hk (le_antisymm hh (hpos k))
  refine ⟨U,d,d j,hU,he,hp,fun i => ⟨hj i (Finset.mem_univ _),hb i⟩,hs,?_⟩
  rw [he,Bridge.trace_conj_mul_conj hU]
  unfold D
  rw [diagonal_mul_diagonal,trace_diagonal]
  simp only [Complex.re_sum,← pow_two,← Complex.ofReal_pow,Complex.ofReal_re]

theorem purity_bound {R : State n m} {t : ℝ} (hr : IsDensityMatrix R) (hx : Test R t) :
    R.det ≠ 0 ∧ ∃ b : ℝ, 0 < b ∧ (R*R).trace.re ≤ (t+1)*b - (n:ℝ)*m*t*b^2 := by
  obtain ⟨U,d,b,hu,he,hb,h,hs,hq⟩ := test_diagonal hr hx
  refine ⟨?_,b,hb,?_⟩
  · have hh := mem_unitaryGroup_iff.mp hu
    have hh' := congrArg Matrix.det hh
    rw [det_mul,det_one] at hh'
    have hne := mul_ne_zero_iff.mp (show U.det * (star U).det ≠ 0 by rw [hh']; exact one_ne_zero)
    rw [he,det_mul,det_mul,det_diagonal]
    exact mul_ne_zero (mul_ne_zero hne.1 (Finset.prod_ne_zero_iff.mpr fun i _ =>
      Complex.ofReal_ne_zero.mpr (hb.trans_le (h i).1).ne')) hne.2
  rw [hq]
  calc
    _ ≤ ∑ i, ((t+1)*b*d i-t*b^2) := Finset.sum_le_sum fun i _ => by
      nlinarith only [mul_nonneg (sub_nonneg.mpr (h i).1) (sub_nonneg.mpr (h i).2)]
    _ = _ := by
      rw [Finset.sum_sub_distrib,← Finset.mul_sum,hs]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_mul]
      ring

end Kondra

end OpenQuantumProblem15
