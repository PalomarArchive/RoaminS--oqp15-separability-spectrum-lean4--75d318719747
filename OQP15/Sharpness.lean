module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.Pair

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Sharpness

abbrev J := Fin 3 × Fin 3
noncomputable def a (i : J) : ℂ := if i = (0,1) ∨ i = (1,0) then 1 else 0
noncomputable def b (i : J) : ℂ := if i = (0,2) ∨ i = (2,0) then 1 else 0
noncomputable def P : Matrix J J ℂ := (1/2 : ℂ) • (Pair.dyad a + Pair.dyad b)

theorem herm : P.IsHermitian := by
  have ha : (Pair.dyad a).IsHermitian := (posSemidef_vecMulVec_self_star a).isHermitian
  have hb : (Pair.dyad b).IsHermitian := (posSemidef_vecMulVec_self_star b).isHermitian
  rw [P, IsHermitian, conjTranspose_smul, conjTranspose_add,ha.eq,hb.eq]
  norm_num

theorem square : P * P = P := by
  have aux (u v : J → ℂ) : Pair.dyad u * Pair.dyad v =
      (star u ⬝ᵥ v) • vecMulVec u (star v) := by
    ext i j
    simp only [Matrix.mul_apply,Pair.dyad_apply,Matrix.smul_apply,smul_eq_mul,
      vecMulVec_apply,dotProduct,Pi.star_apply,Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have haa : star a ⬝ᵥ a = 2 := by norm_num [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_succ,a]
  have hbb : star b ⬝ᵥ b = 2 := by norm_num [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_succ,b]
  have hab : star a ⬝ᵥ b = 0 := by norm_num [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_succ,a,b]
  have hba : star b ⬝ᵥ a = 0 := by norm_num [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_succ,a,b]
  simp only [P,Matrix.smul_mul,Matrix.mul_smul,add_mul,mul_add,aux,haa,hbb,hab,hba,
    zero_smul,add_zero,zero_add]
  unfold Pair.dyad
  module

theorem tr : P.trace = 2 := by
  norm_num [P,Matrix.trace,Fintype.sum_prod_type,Fin.sum_univ_succ,a,b]

noncomputable def z (s : ℝ) (i : J) : ℂ :=
  if i = (0,0) then s else if i = (1,1) ∨ i = (2,2) then -1 else 0

set_option maxHeartbeats 900000 in
theorem test (x s : ℝ) :
    star (z s) ⬝ᵥ (partialTranspose
      (((9 + 2 * x : ℝ) : ℂ)⁻¹ • (1 + (x : ℂ) • P))).mulVec (z s) =
      (((9 + 2 * x)⁻¹ * (s^2 + 2 - 2*s*x) : ℝ) : ℂ) := by
  push_cast
  norm_num [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_succ,z,partialTranspose,
    P,a,b,Matrix.one_apply]
  ring

end Sharpness

theorem rank_two_two_level_not_appt_gt_sqrt2 (x : ℝ) (hx : Real.sqrt 2 < x) :
    ∃ P : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
      P.IsHermitian ∧ P * P = P ∧ P.trace = 2 ∧
      ¬ IsAbsolutelyPPT (((9 + 2 * x : ℝ) : ℂ)⁻¹ • (1 + (x : ℂ) • P)) := by
  refine ⟨Sharpness.P,Sharpness.herm,Sharpness.square,Sharpness.tr,?_⟩
  intro h
  have hp := h 1 (Submonoid.one_mem _)
  rw [one_mul,star_one,mul_one] at hp
  have hn := (Complex.nonneg_iff.mp
    (hp.dotProduct_mulVec_nonneg (Sharpness.z (Real.sqrt 2)))).1
  rw [Sharpness.test,Complex.ofReal_re] at hn
  have hs : 0 < Real.sqrt 2 := by positivity
  have hx0 := hs.trans hx
  exact (not_lt.mpr hn) (mul_neg_of_pos_of_neg (by positivity)
    (by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),mul_lt_mul_of_pos_left hx hs]))

end OpenQuantumProblem15
