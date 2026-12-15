module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleBlade
public import OQP15.TriangleSchur

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr
variable {X Y Z : Vec9} {r t b : ℝ} {D : Big} {w : Idx → ℝ}

theorem scale_tail (hx : Tail X) (z : ℂ) : Tail (z • X) := by
  constructor <;> intro i <;> simp [hx.1,hx.2]

theorem blade_cost (hw : IsProductPositive W) (ht : Top W) (hr : W.trace = 1)
    (hp : 0 < peak W) (hv : Side v) (hx : Tail X) :
    ‖pairing W X (blade v)‖^2 ≤ vn X^2*(capK W/2 * vn (blade v)^2) := by
  have hh : Side (-v) := by rw [Side,Pi.neg_apply,hv,neg_zero]
  have hn : vn (-v) = vn v := by
    simpa only [neg_one_smul,norm_neg,norm_one,one_mul] using vn_smul (-1:ℂ) v
  have he := mid_cost hw ht hp hh hv hx
  rw [hn,← add_mul] at he
  rw [blade_size hv,← feeK_sq W hr]
  have ha := pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [mul_pow,mul_pow] at ha
  unfold blade
  linarith only [ha]

theorem bell_qf (W : Big) (z : ℂ) :
    qf W (z • antisym) = bell W * vn (z • antisym)^2 := by
  rw [qf_scale,vn_smul,mul_pow,antisym_sq,bell]
  ring

theorem blade_strict (ha : Aligned W t b) (hw : IsProductPositive W) (ht : Top W)
    (hr : W.trace = 1) (hp : 0 < peak W) (hv : Side v) (z : ℂ)
    (hn : blade v + z • antisym ≠ 0) {g : ℝ} (hd : 0 < min t b-width W/2-g)
    (hk : capK W/2 < (-bell W-g)*(min t b-width W/2-g)) :
    qf W (blade v + z • antisym) < -g*vn (blade v + z • antisym)^2 := by
  have hh : bell W < -g := by
    have he := pos_of_mul_pos_left (lt_of_le_of_lt (div_nonneg (capK_nonneg W) (by norm_num)) hk) hd.le
    linarith
  exact upper_schur hw.1 (mid_orth (-v) v (scale_tail antisym_tail z))
    (show width W/2-min t b < -g by linarith) hh (by linarith only [hk] :
      capK W/2 < (-g-(width W/2-min t b))*(-g-bell W))
    (blade_value ha hw hv) (bell_qf W z).le (blade_cost hw ht hr hp hv (scale_tail antisym_tail z)) hn

end Triangle

end OpenQuantumProblem15
