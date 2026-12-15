module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleFar
public import OQP15.TriangleSingularValues

@[expose] public section

/- OQP15.TrianglePT -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr
variable {X Y Z : Vec9} {r t b : ℝ} {D : Big} {w : Idx → ℝ}

noncomputable def antisym : Vec9 := center 1 2 - center 2 1

theorem antisym_tail : Tail antisym := by
  constructor <;> intro i <;> simp [antisym,center]

theorem antisym_sq : vn antisym ^2 = 2 := by
  rw [tail_size antisym_tail]
  norm_num [antisym,center,Pi.single_apply]

theorem pt_eval (ha : Aligned W t b) (hx : Tail X) :
    qf (partialTranspose (proj (linkVec W))) X =
    t^2*‖X (1,1)‖^2 + b^2*‖X (2,2)‖^2 +
    2*t*b*(star (X (1,2))*X (2,1)).re := by
  have he (z : ℂ) : ((‖z‖^2:ℝ):ℂ) = star z*z := by
    rw [Complex.star_def,Complex.conj_mul',Complex.ofReal_pow]
  rw [tail_form hx]
  simp only [Fin.sum_univ_two,show (0:J).succ = (1:I) from rfl,show (1:J).succ = (2:I) from rfl,
    partialTranspose,proj,linkVec,vecMulVec,Matrix.of_apply,Pi.star_apply,ha.d11,ha.d22,ha.z12,ha.z21,
    real_star,star_zero,zero_mul,mul_zero,zero_add,add_zero]
  let z := star (X (1,2))*X (2,1)
  have heq : star z = star (X (2,1))*X (1,2) := by rw [show z = star (X (1,2))*X (2,1) from rfl,star_mul,star_star]
  have h (z : ℂ) : (star z).re = z.re := by simp
  have hn : (t^2*‖X (1,1)‖^2 + b^2*‖X (2,2)‖^2 + 2*t*b*z.re) =
      ((t:ℂ)^2*((‖X (1,1)‖^2:ℝ):ℂ) + (b:ℂ)^2*((‖X (2,2)‖^2:ℝ):ℂ) +
        ((t*b:ℝ):ℂ)*(z+star z)).re := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_mul,
      Complex.add_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_re,
      Complex.re_ofReal_mul,Complex.add_re,h]
    ring
  change _ = t^2*‖X (1,1)‖^2 + b^2*‖X (2,2)‖^2 + 2*t*b*z.re
  rw [hn,he,he,heq,Complex.ofReal_mul]
  unfold z
  congr 1
  ring

theorem pt_high (ha : Aligned W t b) (hw : IsProductPositive W) (ht : Top W)
    (hx : Tail X) : qf (partialTranspose (proj (linkVec W))) X ≤ peak W^2 * vn X^2 := by
  obtain ⟨h1,h2⟩ := ha.bound hw ht
  rw [pt_eval ha hx,tail_size hx,mul_add,mul_add,mul_add]
  have he (z w : ℂ) : 2*(star z*w).re ≤ ‖z‖^2+‖w‖^2 := by
    have hh := Complex.re_le_norm (star z*w)
    rw [norm_mul,norm_star] at hh
    nlinarith only [hh,sq_nonneg (‖z‖-‖w‖)]
  have hb : t*b ≤ peak W^2 := by
    rw [sq]
    exact mul_le_mul h1 h2 ha.b_pos (peak_nonneg hw)
  linarith only [mul_le_mul_of_nonneg_left (he (X (1,2)) (X (2,1))) (mul_nonneg ha.t_pos ha.b_pos),
    mul_le_mul_of_nonneg_right hb (add_nonneg (sq_nonneg ‖X (1,2)‖) (sq_nonneg ‖X (2,1)‖)),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.t_pos h1 2) (sq_nonneg ‖X (1,1)‖),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.b_pos h2 2) (sq_nonneg ‖X (2,2)‖)]

theorem pt_low (ha : Aligned W t b) :
    qf (partialTranspose (proj (linkVec W))) antisym = -2*t*b := by
  rw [pt_eval ha antisym_tail]
  norm_num [antisym,center,Pi.single_apply]

end Triangle

end OpenQuantumProblem15

end

/- OQP15.TriangleCoreUpper -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr
variable {X Y Z : Vec9} {r t b : ℝ} {D : Big} {w : Idx → ℝ}

noncomputable def fee (W : Big) : Big :=
  (1:M) ⊗ₖ piece W 0 0 + piece (rev W) 0 0 ⊗ₖ (1:M)

theorem fee_pos (hw : IsProductPositive W) (X : Vec9) : 0 ≤ qf (fee W) X := by
  have hh : (1:M).PosSemidef := PosSemidef.one
  have he : (fee W).PosSemidef :=
    (hh.kronecker (piece_pos hw 0)).add ((piece_pos (rev_bp hw) 0).kronecker hh)
  exact (Complex.nonneg_iff.mp (he.dotProduct_mulVec_nonneg X)).1

theorem fee_eval (W : Big) : qf (fee W) antisym = width W := by
  rw [tail_form antisym_tail]
  simp [fee,antisym,center,Pi.single_apply,Fin.sum_univ_two,width,flank_eq,piece,rev,
    Matrix.one_apply]
  ring

theorem core_budget (hw : IsProductPositive W) (ht : Top W) (hr : W.trace = 1)
    (hc : 0 < peak W) (hx : Tail X) :
    peak W * (qf W X + qf (fee W) X) - qf (partialTranspose (proj (linkVec W))) X ≤
      (peak W*(1-peak W+width W)-tau W^2) * vn X^2 := by
  have he := qf_bp_upper (rema_bp hw ht hc) X
  rw [core_form hx,remainder_trace hw ht hr] at he
  simpa only [qf,rema,fee,sub_mulVec,smul_mulVec,add_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,dotProduct_add,Complex.sub_re,Complex.re_ofReal_mul,Complex.add_re,add_assoc] using he

theorem core_upper (ha : Aligned W t b) (hw : IsProductPositive W) (ht : Top W)
    (hr : W.trace = 1) (hc : 0 < peak W) (hx : Tail X) :
    qf W X ≤ capH W * vn X^2 := by
  apply le_of_mul_le_mul_left _ hc
  have he := capH_diag hw ht hr hc
  rw [remainder_trace hw ht hr] at he
  linarith only [core_budget hw ht hr hc hx,pt_high ha hw ht hx,
    mul_nonneg hc.le (fee_pos hw X),congrArg (fun z => z*vn X^2) he]

noncomputable def bell (W : Big) := qf W antisym / 2

theorem bell_upper (ha : Aligned W t b) (hw : IsProductPositive W)
    (ht : Top W) (hr : W.trace = 1) (hc : 0 < peak W) :
    peak W * bell W ≤ peak W * (1-peak W+width W/2) - (t^2+b^2+t*b) := by
  have he := core_budget hw ht hr hc antisym_tail
  rw [pt_low ha,fee_eval,antisym_sq,ha.tau_eq hw ht] at he
  unfold bell
  linarith

end Triangle

end OpenQuantumProblem15

end
