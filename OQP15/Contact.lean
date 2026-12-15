module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.Pair

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

variable {N M : Type} [Fintype N] [Fintype M]

theorem IsSeparable.positive {R : Matrix (N × M) (N × M) ℂ}
    (h : IsSeparable R) : R.PosSemidef := by
  obtain ⟨r,p,a,b,hp,_,ha,hb,rfl⟩ := h
  exact Matrix.posSemidef_sum _ (fun i _ =>
    ((ha i).1.kronecker (hb i).1).smul (hp i))

theorem IsSeparable.ppt {R : Matrix (N × M) (N × M) ℂ}
    (h : IsSeparable R) : IsPPT R := h.partialTranspose_of.positive

theorem IsAbsolutelySeparable.appt [DecidableEq N] [DecidableEq M]
    {R : Matrix (N × M) (N × M) ℂ} (h : IsAbsolutelySeparable R) :
    IsAbsolutelyPPT R := fun U hu => (h U hu).ppt

namespace Contact

theorem no_flat_pair (X Y : Matrix N M ℂ)
    (h : X * Xᴴ = Y * Yᴴ) (k : Xᴴ * Y = 0) : X = 0 := by
  have t : Xᴴ * X * (Xᴴ * X) = 0 := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc Xᴴ X Xᴴ,h,
      ← Matrix.mul_assoc,k,Matrix.zero_mul,Matrix.zero_mul]
  have u : (Xᴴ * X)ᴴ * (Xᴴ * X) = 0 := by
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] using t
  exact Matrix.conjTranspose_mul_self_eq_zero.mp
    (Matrix.conjTranspose_mul_self_eq_zero.mp u)

theorem scalar_on_pair (X Y : Matrix N M ℂ) (w p q : ℂ) (hX : X ≠ 0) (hw : w ≠ 0)
    (h : (w*(p-q)) • (X * Xᴴ - Y * Yᴴ) = 0)
    (k : (w*(p-q)) • (Xᴴ * Y) = 0) : p = q := by
  by_contra hn
  have h0 := mul_ne_zero hw (sub_ne_zero.mpr hn)
  exact hX (no_flat_pair X Y (sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left h0))
    ((smul_eq_zero.mp k).resolve_left h0))

theorem price (a b c : ℝ) (ha : b ≤ a) (hb : c ≤ b) (hc : 0 ≤ c) :
    0 ≤ 2*b*c ∧ 2*b*c ≤ 2*a*c ∧ 2*a*c ≤ a*b+c*(a+b)-c^2 := by
  exact ⟨by have := hc.trans hb; positivity, by nlinarith,
    by nlinarith [mul_nonneg (show 0 ≤ a+c by linarith) (sub_nonneg.mpr hb)]⟩

theorem budget (a b c r f g j s h : ℝ) :
    r*(a^2+b^2+c^2) - (2*f*(a*b+c*(a+b)-c^2)+4*g*a*c+4*j*b*c) +
      c*(2*c*s+2*h*(a+b-2*c))-c^2*s =
    r*(a^2+b^2)-2*f*a*b+2*(h-f-2*g)*a*c+2*(h-f-2*j)*b*c+
      (r+s-4*h+2*f)*c^2 := by ring

theorem abel (a b c d x y z w : ℝ)
    (ha : a ≤ 221/100) (hc : 13/10 ≤ c) (hd : 13/10 ≤ d)
    (hs : a+b+c+d ≤ 619/100)
    (hx : y ≤ x) (hy : z ≤ y) (hz : w ≤ z) (hw : 0 ≤ w)
    (ht : 256*x+144*y+144*z-81*w ≤ 593) :
    a*(1+x)+b*(1+y)+c*(1+z)+d*(1+w) ≤ 9+x+y+z+w := by
  have H1 := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hx)
  have H2 := mul_le_mul_of_nonneg_right (show a+b ≤ 359/100 by linarith) (sub_nonneg.mpr hy)
  have H3 := mul_le_mul_of_nonneg_right (show a+b+c ≤ 489/100 by linarith) (sub_nonneg.mpr hz)
  have H4 := mul_le_mul_of_nonneg_right hs hw
  linarith only [H1,H2,H3,H4,hs,ht,hx,hy,hz,hw]

theorem small_energy (F β E Z : ℝ) (he : 0 ≤ E) (hf : F ≤ -6/100)
    (hb : β ≤ -6) (hz : Z^2 ≤ 107/100*E) : F+β*E+Z < 0 := by
  linarith [sq_nonneg (Z-1/10),mul_le_mul_of_nonneg_right hb he]

theorem large_energy (F β t Z C e b : ℝ)
    (he : e ≤ t) (hb : β ≤ -b) (hz : Z ≤ C*t)
    (hc : C ≤ 2*b*e) (hp : 0 ≤ b) (hf : F-b*e^2+C*e < 0) :
    F+β*t^2+Z < 0 := by
  linarith only [hf,hz,mul_le_mul_of_nonneg_right hb (sq_nonneg t),
    mul_nonneg hp (sq_nonneg (t-e)),mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr he)]

end Contact
end OpenQuantumProblem15
