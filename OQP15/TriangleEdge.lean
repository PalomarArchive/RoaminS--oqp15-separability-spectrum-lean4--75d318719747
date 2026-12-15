module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleCoupled

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr
variable {X Y Z : Vec9} {r t b : ℝ} {D : Big} {w : Idx → ℝ}

theorem head_value (W : Big) (z : ℂ) : qf W (z • origin) = ‖z‖^2 * peak W := by
  rw [qf_scale,qf,origin,coordinate,center_col]
  rfl

theorem stationary (hw : IsProductPositive W) (ht : Top W)
    (hu : Side u) (hv : Side v) (z : ℂ) : pairing W (mid u v) (z • origin) = 0 := by
  unfold Side at hu hv
  have hh := first_order hw.1 ht
  rw [pairing,Matrix.mulVec_smul,dotProduct_smul]
  have he : star (mid u v) ⬝ᵥ W *ᵥ origin = 0 := by
    simp [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_three,origin,center_col,
      mid,along,across,Pair.prod,e,axis,Pi.single_apply,hu,hv,hh.1 1 (by decide),
      hh.1 2 (by decide),hh.2 1 (by decide),hh.2 2 (by decide)]
  rw [he,smul_zero]

theorem edge_qf (hw : IsProductPositive W) (ht : Top W) (hu : Side u) (hv : Side v)
    (z : ℂ) : qf W (edge z u v) ≤ peak W * vn (edge z u v)^2 := by
  rw [edge_size z hu hv,edge,qf_sum hw.1,stationary hw ht hu hv,head_value,Complex.zero_re]
  have he := hessian hw ht u v
  rw [middle_norm hu] at he
  unfold mid
  linarith only [he]

theorem mid_cost_sq (hw : IsProductPositive W) (ht : Top W) (hr : W.trace = 1)
    (hp : 0 < peak W) (hu : Side u) (hv : Side v) (hx : Tail X) :
    ‖pairing W X (mid u v)‖^2 ≤ vn X^2 * (capK W * (vn v^2+vn u^2)) := by
  have he := pow_le_pow_left₀ (norm_nonneg _) (mid_cost hw ht hp hu hv hx) 2
  rw [mul_pow] at he
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← feeK_sq W hr]
  have h := mul_nonneg (feeK_pos hw) (feeK_pos (rev_bp hw))
  linarith only [sq_nonneg (feeK W * vn u-feeK (rev W)*vn v),
    mul_nonneg h (add_nonneg (sq_nonneg (vn v)) (sq_nonneg (vn u)))]

theorem edge_cost (hw : IsProductPositive W) (ht : Top W) (hr : W.trace = 1)
    (hp : 0 < peak W) (hu : Side u) (hv : Side v) (hx : Tail X) (z : ℂ) :
    ‖pairing W X (edge z u v)‖^2 ≤ vn X^2 * ((xi W^2+capK W) * vn (edge z u v)^2) := by
  let f := feeK W * vn v + feeK (rev W) * vn u
  have he : ‖pairing W X (edge z u v)‖ ≤ vn X * (xi W * ‖z‖ + f) := by
    rw [edge,pairing,mulVec_add,dotProduct_add,mul_add]
    exact (norm_add_le _ _).trans (add_le_add (root_cost hw ht hx z) (mid_cost hw ht hp hu hv hx))
  apply (pow_le_pow_left₀ (norm_nonneg _) he 2).trans
  rw [mul_pow,edge_size z hu hv,← feeK_sq W hr]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold f
  have h := mul_nonneg (feeK_pos hw) (feeK_pos (rev_bp hw))
  linarith only [sq_nonneg (feeK W*vn u-feeK (rev W)*vn v),
    sq_nonneg (xi W*vn v-feeK W*‖z‖),sq_nonneg (xi W*vn u-feeK (rev W)*‖z‖),
    mul_nonneg h (add_nonneg (sq_nonneg ‖z‖) (add_nonneg (sq_nonneg (vn v)) (sq_nonneg (vn u))))]

end Triangle

end OpenQuantumProblem15
