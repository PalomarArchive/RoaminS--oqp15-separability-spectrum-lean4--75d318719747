module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.Contact

@[expose] public section

open scoped Matrix ComplexOrder
open Matrix
namespace OpenQuantumProblem15.Contact

variable {N M : Type} [Fintype N] [Fintype M]

theorem overlap_trace (X Y : Matrix N M ℂ) :
    ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).trace = ((X * Xᴴ) * (Y * Yᴴ)).trace := by
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc,Matrix.trace_mul_comm Yᴴ]
  simp only [Matrix.mul_assoc]

theorem swap_trace (A B : Matrix N N ℂ) (u v : ℝ) :
    (((u • A - v • B) * (u • A - v • B)).trace).re =
    u^2 * (A*A).trace.re + v^2 * (B*B).trace.re - 2*u*v*(A*B).trace.re := by
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_mul_comm B A,
    Complex.real_smul,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem contact_gap (X Y : Matrix N M ℂ) (u v δ Δ C D n : ℝ)
    (hn : 0 < n) (hd : 0 ≤ δ)
    (hx : 1 ≤ n * ((X*Xᴴ)*(X*Xᴴ)).trace.re)
    (hy : 1 ≤ n * ((Y*Yᴴ)*(Y*Yᴴ)).trace.re)
    (hk : 0 ≤ ((Xᴴ * Y)ᴴ * (Xᴴ * Y)).trace.re)
    (hs : δ * (((u • (X*Xᴴ) - v • (Y*Yᴴ)) *
      (u • (X*Xᴴ) - v • (Y*Yᴴ))).trace).re ≤ Δ*C)
    (ht : δ*(u^2+v^2)*((Xᴴ * Y)ᴴ * (Xᴴ * Y)).trace.re ≤ Δ*D) :
    δ*(u^2+v^2) ≤ n*Δ*(C+D) := by
  rw [swap_trace] at hs
  rw [overlap_trace] at ht hk
  linarith only [mul_le_mul_of_nonneg_left hx (mul_nonneg hd (sq_nonneg u)),
    mul_le_mul_of_nonneg_left hy (mul_nonneg hd (sq_nonneg v)),
    mul_le_mul_of_nonneg_left (add_le_add hs ht) hn.le,
    mul_nonneg (mul_nonneg (mul_nonneg hn.le hd) (sq_nonneg (u-v))) hk]

theorem gap_strict (u v δ Δ n C : ℝ) (hd : 0 < δ) (hu : u ≠ 0) (hn : 0 ≤ n)
    (hc : 0 ≤ C) (h : δ*(u^2+v^2) ≤ n*Δ*C) : 0 < Δ := by
  by_contra! h0
  exact (not_lt.mpr (h.trans (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hn h0) hc))) (by positivity)

theorem abel_extended (a b c d x y z w : ℝ)
    (ha : a ≤ 221/100 ∨ (a ≤ 228/100 ∧ a+b+c+d ≤ 6))
    (hc : 6/5 ≤ c) (hd : 6/5 ≤ d) (hs : a+b+c+d ≤ 619/100)
    (hx : y ≤ x) (hy : z ≤ y) (hz : w ≤ z) (hw : 0 ≤ w)
    (ht : 256*x+144*y+144*z-81*w ≤ 593) :
    a*(1+x)+b*(1+y)+c*(1+z)+d*(1+w) ≤ 9+x+y+z+w := by
  have H2 := mul_le_mul_of_nonneg_right (show a+b ≤ 379/100 by linarith) (sub_nonneg.mpr hy)
  have H3 := mul_le_mul_of_nonneg_right (show a+b+c ≤ 499/100 by linarith) (sub_nonneg.mpr hz)
  have H4 := mul_le_mul_of_nonneg_right hs hw
  rcases ha with h|⟨h,H⟩
  · have H1 := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hx)
    linarith only [H1,H2,H3,H4,hs,ht,hx,hy,hz,hw]
  · have H1 := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hx)
    linarith only [H1,H2,H3,H4,H,ht,hx,hy,hz,hw]

theorem low_marginal (F β E Z : ℝ) (he : 0 ≤ E) (hf : F ≤ -14/100)
    (hb : β ≤ -6) (hz : Z^2 ≤ 256/100*E) : F+β*E+Z < 0 := by
  linarith [sq_nonneg (Z-1/4),mul_le_mul_of_nonneg_right hb he]

end OpenQuantumProblem15.Contact
