module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleNodes

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle

theorem four_const (y a : ℂ) (f : ℂ → ℂ) :
    four y (fun b => a*f b) = a*four y f := by unfold four; ring

theorem mono_four (p q r t : ℕ) (x y : ℂ) :
    four y (mono p q r t x) =
    (x^p * star x^q) * four y (fun b => b^r * star b^t) :=
  four_const y _ _

theorem mono_mixed (p q r t : ℕ) (hr : r ≤ 2) (ht : t ≤ 2) (hne : r ≠ t) :
    twelve (mono p q r t) = 0 := by
  have hh (s) : sixth s (mono p q r t) = 0 := by
    have hz : (0:ℂ)^r * star (0:ℂ)^t = 0 := by
      by_cases h : r=0
      · subst r
        simp [zero_pow (Ne.symm hne)]
      rw [zero_pow h,zero_mul]
    unfold sixth
    simp only [mono,mono_four,four_cancel _ r t hr ht hne,hz,mul_zero,add_zero,zero_div]
  rw [twelve,hh,hh,mul_zero,mul_zero,add_zero]

theorem four_diag (y : ℂ) (r : ℕ) :
    four y (fun b => b^r * star b^r) = (y*star y)^r := by
  have he (z : ℂ) : z^r * star z^r = (z*star z)^r := (mul_pow _ _ _).symm
  have hn (z : ℂ) : (-z)*star (-z) = z*star z := by rw [star_neg,neg_mul_neg]
  have hi : Complex.I*y*star (Complex.I*y) = y*star y := by
    rw [star_mul,imag_star]
    linear_combination -(y*star y)*Complex.I_sq
  simp only [four,he,hn,hi]
  ring

theorem mono_tail {s : ℝ} (hs : s=lo ∨ s=hi) (p q r : ℕ) :
    sixth s (mono p q (r+1) (r+1)) =
      (((s/2)*(shiftR s)^(p+q)*(spanR s)^r:ℝ):ℂ) := by
  have hy : (Real.sqrt (spanR s):ℂ) * star (Real.sqrt (spanR s):ℂ) = (spanR s:ℂ) := by
    rw [real_star,← sq,← Complex.ofReal_pow,Real.sq_sqrt (radial hs).1.le]
  rw [real_star] at hy
  simp only [sixth,mono,mono_four,four_diag,hy,real_star,zero_pow (Nat.succ_ne_zero r),
    zero_mul,mul_zero,add_zero,zero_div,← prob_mass hs,Complex.ofReal_mul,
    Complex.ofReal_pow]
  simp only [pow_add,pow_one]
  ring

theorem mono_head (s : ℝ) (p q : ℕ) :
    sixth s (mono p q 0 0) =
      let x : ℂ := shiftR s
      let v := Complex.I*(Real.sqrt (spanR s):ℂ)
      (prob s:ℂ)*x^(p+q)+(1-(prob s:ℂ))*(((x+v)^p*(x-v)^q+(x-v)^p*(x+v)^q)/2) := by
  have he (x : ℂ) : four x (mono p q 0 0 (shiftR s)) =
      (shiftR s:ℂ)^(p+q) := by rw [mono_four,four_diag,real_star,pow_add,pow_zero,mul_one]
  simp only [sixth,mono,pow_zero,mul_one,real_star,he,star_add,star_sub,star_mul,
    imag_star,neg_mul,← sub_eq_add_neg,sub_neg_eq_add,mul_comm (Real.sqrt (spanR s):ℂ)]

end Triangle

end OpenQuantumProblem15
