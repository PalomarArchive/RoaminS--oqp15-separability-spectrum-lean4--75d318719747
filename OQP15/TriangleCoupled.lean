module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleSpillControl

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr
variable {X Y Z : Vec9} {r t b : ℝ} {D : Big} {w : Idx → ℝ}

noncomputable def feeK (W : Big) := budget W / (Real.sqrt 2 * peak W)

theorem feeK_pos (hw : IsProductPositive W) : 0 ≤ feeK W :=
  div_nonneg (budget_nn hw) (mul_nonneg (Real.sqrt_nonneg _) (peak_nonneg hw))

theorem feeK_sq (W : Big) (hr : W.trace = 1) :
    (feeK W + feeK (rev W))^2 = capK W := by
  rw [feeK,feeK,rev_peak,← add_div,budget_add W hr,div_pow,mul_pow,Real.sq_sqrt (by norm_num)]
  rfl

theorem feeK_calc (W : Big) (hp : 0 < peak W) :
    peak W^2 * feeK W^2 = budget W^2/2 := by
  rw [feeK,div_pow,mul_pow,Real.sq_sqrt (by norm_num)]
  field_simp

theorem capK_nonneg (W : Big) : 0 ≤ capK W := by unfold capK; positivity

theorem cost_bound (hx : Tail X) (Y : Vec9) (W : Big) :
    ‖pairing W X Y‖ ≤ vn X * vn (corner (W *ᵥ Y)) := by
  rw [pairing,← tail_dot hx]
  exact norm_dot_le _ _

theorem mid_cost (hw : IsProductPositive W) (ht : Top W) (hp : 0 < peak W)
    (hu : Side u) (hv : Side v) (hx : Tail X) :
    ‖pairing W X (mid u v)‖ ≤ vn X * (feeK W * vn v + feeK (rev W) * vn u) := by
  have ha : vn (corner (W *ᵥ along v)) ≤ feeK W * vn v := by
    apply le_of_sq_le_sq _ (mul_nonneg (feeK_pos hw) (vn_nonneg _))
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
    rw [mul_pow,← mul_assoc,feeK_calc W hp]
    exact along_control hw ht hv
  have hb : vn (corner (W *ᵥ across u)) ≤ feeK (rev W) * vn u := by
    apply le_of_sq_le_sq _ (mul_nonneg (feeK_pos (rev_bp hw)) (vn_nonneg _))
    have hh := feeK_calc (rev W) (by rwa [rev_peak])
    rw [rev_peak] at hh
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
    rw [mul_pow,← mul_assoc,hh]
    exact across_control hw ht hu
  have he : pairing W X (mid u v) = pairing W X (along v) + pairing W X (across u) := by
    rw [pairing,mid,mulVec_add,dotProduct_add]
    rfl
  rw [he,mul_add]
  exact (norm_add_le _ _).trans (add_le_add
    ((cost_bound hx _ _).trans (mul_le_mul_of_nonneg_left ha (vn_nonneg _)))
    ((cost_bound hx _ _).trans (mul_le_mul_of_nonneg_left hb (vn_nonneg _))))

theorem root_cost (hw : IsProductPositive W) (ht : Top W) (hx : Tail X) (z : ℂ) :
    ‖pairing W X (z • origin)‖ ≤ vn X * (xi W * ‖z‖) := by
  have he := le_of_sq_le_sq (origin_corner hw ht).le (xi_pos W)
  rw [pairing,Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul,norm_mul]
  have hh := (cost_bound hx origin W).trans (mul_le_mul_of_nonneg_left he (vn_nonneg _))
  rw [mul_comm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)

end Triangle

end OpenQuantumProblem15
