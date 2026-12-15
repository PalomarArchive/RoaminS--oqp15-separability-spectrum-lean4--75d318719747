module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.Pair

@[expose] public section

namespace OpenQuantumProblem15.Tube

theorem quadrature (D : ℝ → ℝ → ℝ)
    (a b c d e f g h i j : ℝ)
    (hD : ∀ s y, D s y = a+b*(3-s)+c*y+d*(s-y)+e*((3-s)^2/12-y)
      +f*(3-s)*(s-y)+g*(3-s)*y+h*y^2+i*y*(s-y)+j*(s-y)^2) :
    32/33*(3/4*D (3/4) (1/4) + 1/4*D (3/4) (3/4)) +
    1/33*(3/4*D 9 3 + 1/4*D 9 9) =
      a+2*b+c/2+d/2+h+i/2+j := by
  simp only [hD]
  ring

theorem fourier_cost (x y : ℝ) :
    3/8*(x^2+4*x*y) ≤ (x+y)^2/2 := by
  nlinarith only [sq_nonneg (x-2*y)]

theorem peak (m : ℝ) (hm : 24/100 ≤ m)
    (he : 2*m*(1/3-m) ≤ 311/10000) : 276/1000 < m := by
  by_contra! h
  nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr h)]

theorem variance (c : ℝ) (hc : 418/1000 ≤ c) (hu : c ≤ 529/1000)
    (he : (c-4134/10000)*(5334/10000-c) ≤ (192/10000)^2) : False := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hu)]

theorem slope (a z e : ℝ) (ha : 4136/10000 ≤ a) (hz : 4078/10000 ≤ z)
    (hu : a ≤ 4138/10000) (he : z ≤ a)
    (hs : 2*(529/1000)^2*(a^2-z^2)*(a-2365/10000) ≤ a*e^2) :
    a-z ≤ 26/5*e^2 := by
  have H := mul_le_mul_of_nonneg_right
    (show (8214/10000:ℝ)*(1771/10000) ≤ (a+z)*(a-2365/10000) by
      exact mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith))
    (sub_nonneg.mpr he)
  linarith only [H,hs,mul_le_mul_of_nonneg_right hu (sq_nonneg e),sq_nonneg e]

theorem excluded (t a z e : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (he : 0 ≤ e)
    (he' : e ≤ 254/100000 + (305/10000)*t)
    (hl : 41/100000+541/100000*t ≤ a-z)
    (hu : a-z ≤ 26/5*e^2) : False := by
  have E := mul_self_le_mul_self he he'
  nlinarith only [hl,hu,E,mul_nonneg ht (sub_nonneg.mpr ht'),ht,ht']

end OpenQuantumProblem15.Tube
