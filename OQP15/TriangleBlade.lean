module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleCoreUpper
public import OQP15.TriangleEdge

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr
variable {X Y Z : Vec9} {r t b : ℝ} {D : Big} {w : Idx → ℝ}

theorem arm_upper (hw : IsProductPositive W) (hv : Side v) :
    qf W (along v) ≤ flank W * vn v^2 := by
  let R := masked W (e 0) cutV
  have hh : R.trace.re = flank W := by
    simp [R,masked,cutV,e,axis,Pi.single_apply,Matrix.trace,Pair.prod,
      Fintype.sum_prod_type,Fin.sum_univ_three,flank_eq]
  have hu : e 0 * e 0 = e 0 := by
    funext i
    simp [e,axis,Pi.single_apply]
  have he : cutV * v = v := by
    funext i
    by_cases h : i=0
    · rw [h,Pi.mul_apply,hv,mul_zero]
    simp [h,cutV]
  have hn : vn (along v)^2 = vn v^2 := by
    rw [vn_sq,along,prod_dot,show star (e 0) ⬝ᵥ e 0 = 1 from axis_unit _,one_mul,vn_sq]
  have hp := qf_bp_upper (show IsProductPositive R from masked_bp hw _ _) (along v)
  rw [hh,hn] at hp
  change (L (masked W (e 0) cutV) (e 0) v (e 0) v).re ≤ _ at hp
  rw [mask_L,hu,he] at hp
  exact hp

noncomputable abbrev blade (v : V) := mid (-v) v

theorem blade_size (hv : Side v) : vn (blade v)^2 = 2*vn v^2 := by
  have hh : Side (-v) := by rw [Side,Pi.neg_apply,hv,neg_zero]
  rw [blade,mid,middle_norm hh,vn_sq (-v),star_neg,neg_dotProduct,dotProduct_neg,neg_neg,← vn_sq]
  ring

theorem blade_value (ha : Aligned W t b) (hw : IsProductPositive W) (hv : Side v) :
    qf W (blade v) ≤ (width W/2-min t b)*vn (blade v)^2 := by
  have hh : Side (-v) := by rw [Side,Pi.neg_apply,hv,neg_zero]
  have hn : vn (-v)^2 = vn v^2 := by
    rw [vn_sq,star_neg,neg_dotProduct,dotProduct_neg,neg_neg,vn_sq]
  have he : qf W (across (-v)) ≤ flank (rev W)*vn v^2 := by
    rw [across_piece,← along_piece,← hn]
    exact arm_upper (rev_bp hw) hh
  have hg (z : ℂ) (r : ℝ) : (star z * r * -z).re = -r*‖z‖^2 := by
    rw [mul_neg,Complex.neg_re,mul_comm (star z),mul_assoc,Complex.star_def,Complex.conj_mul',
      ← Complex.ofReal_pow,Complex.re_ofReal_mul,Complex.ofReal_re,neg_mul]
  rw [blade_size hv,blade,mid,middle_val hw,ha.link_eq hw hh hv,Complex.add_re,Pi.neg_apply,
    Pi.neg_apply,hg,hg,width]
  have hf := arm_upper hw hv
  rw [side_sq hv] at he hf ⊢
  linarith only [he,hf,mul_le_mul_of_nonneg_right (min_le_left t b) (sq_nonneg ‖v 1‖),
    mul_le_mul_of_nonneg_right (min_le_right t b) (sq_nonneg ‖v 2‖)]

end Triangle

end OpenQuantumProblem15
