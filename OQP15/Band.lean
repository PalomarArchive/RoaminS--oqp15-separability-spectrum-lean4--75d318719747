module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Mathlib

@[expose] public section

namespace OpenQuantumProblem15.Band

theorem form (a b c D : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hD : 47/100 ≤ D) (h : a^2+b^2+c^2=1) :
    a*b+a*c+b*c-D*(b*c)-(1+D)*c^2 ≤ 13/20 := by
  have H := mul_nonneg (sub_nonneg.mpr hD) (add_nonneg (mul_nonneg hb hc) (sq_nonneg c))
  linarith only [H,h,sq_nonneg (13*a-10*b-10*c),sq_nonneg (230*b-563*c),sq_nonneg c]

theorem reciprocal (k : ℝ) (hl : 3/2 ≤ k) (hu : k ≤ 8/5) :
    (5/12)*(k-3/2) ≤ 2/3 - 1/k := by
  have hk : 0 < k := by linarith
  rw [le_sub_comm, div_le_iff₀ hk]
  linarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

theorem secant (h p : ℝ) (hl : 5/8 ≤ h) (hu : h ≤ 2/3) (hp : p ≤ 5/9) :
    h^3-h^2+(1-p)*h/2 + (13/72)*(2/3-h) ≤
    (2/3)^3-(2/3)^2+(1-p)*(2/3)/2 := by
  have H := mul_nonneg (sub_nonneg.mpr hu)
    (show 0 ≤ (2/3-h)^2+(h-5/8)+(5/9-p)/2 by linarith [sq_nonneg (2/3-h)])
  linarith

theorem weight_cap (s E t det : ℝ) (he : 0 ≤ E) (ht : 359/197 ≤ t)
    (hl : -8/9 + 2*t - (32/3)*E ≤ 720*det)
    (hu : 720*det ≤ 16/3 - 12*E - (325/24)*(s-6)) :
    s ≤ 237802/38415 := by
  linarith

theorem support (a b c d x y z w : ℝ)
    (ha : a ≤ 8/5) (hb : b ≤ 8/5) (hc : c ≤ 8/5)
    (hs : a+b+c+d ≤ 237802/38415)
    (hx : y ≤ x) (hy : z ≤ y) (hz : w ≤ z) (hw : 0 ≤ w)
    (hv : 256*x+144*y+144*z-81*w ≤ 593) :
    a*(1+x)+b*(1+y)+c*(1+z)+d*(1+w) ≤ 9+x+y+z+w := by
  have h1 := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hx)
  have h2 := mul_le_mul_of_nonneg_right (show a+b ≤ 16/5 by linarith) (sub_nonneg.mpr hy)
  have h3 := mul_le_mul_of_nonneg_right (show a+b+c ≤ 24/5 by linarith) (sub_nonneg.mpr hz)
  have h4 := mul_le_mul_of_nonneg_right hs hw
  linarith only [h1,h2,h3,h4,hs,hv,hx,hy,hz,hw]

end OpenQuantumProblem15.Band

#print axioms OpenQuantumProblem15.Band.form
#print axioms OpenQuantumProblem15.Band.reciprocal
#print axioms OpenQuantumProblem15.Band.secant
#print axioms OpenQuantumProblem15.Band.weight_cap
#print axioms OpenQuantumProblem15.Band.support

namespace OpenQuantumProblem15.Band

theorem cubic_drop (h p : ℝ) (hu : h ≤ 2/3) (hp : p ≤ h^2+(1-h)^2) :
    h^3-h^2+(1-p)*h/2 + (2/9)*(2/3-h) - (2/3)*(2/3-h)^2 ≤
    (2/3)^3-(2/3)^2+(1-p)*(2/3)/2 := by
  linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hp)]

theorem reciprocal_range (k : ℝ) (hl : 3/2 ≤ k) (hu : k ≤ 42/25) :
    (25/63)*(k-3/2) ≤ 2/3 - 1/k ∧ 2/3 - 1/k ≤ (4/9)*(k-3/2) := by
  have hk : 0 < k := by linarith
  constructor
  · rw [le_sub_comm, div_le_iff₀ hk]
    linarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  · rw [sub_le_comm, le_div_iff₀ hk]
    linarith [sq_nonneg (k-3/2)]

theorem cutoff (T E t det m1 m2 : ℝ)
    (ht1 : 1/14 ≤ T) (ht2 : T ≤ 2/25)
    (hm1 : m1 = T/4) (hm2 : m2 ≤ T^2/10)
    (he : 0 ≤ E) (ht : 359/197 ≤ t)
    (hl : -8/9 + 2*t - (32/3)*E ≤ 720*det)
    (hu : 720*det ≤ 16/3 - 12*E - 720*((2/9)*m1 - (2/3)*m2)) :
    False := by
  have h := mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr ht2)
  linarith

theorem rank_four_support (a b c d x y z w : ℝ)
    (_ha : 3/2 ≤ a) (hb : 3/2 ≤ b) (hc : 3/2 ≤ c) (hd : 3/2 ≤ d)
    (hs : a+b+c+d ≤ 309/50)
    (hx : y ≤ x) (hy : z ≤ y) (hz : w ≤ z) (hw : 0 ≤ w)
    (hv : 256*x+144*y+144*z-81*w ≤ 593) :
    a*(1+x)+b*(1+y)+c*(1+z)+d*(1+w) ≤ 9+x+y+z+w := by
  have h1 := mul_le_mul_of_nonneg_right (show a ≤ 42/25 by linarith) (sub_nonneg.mpr hx)
  have h2 := mul_le_mul_of_nonneg_right (show a+b ≤ 159/50 by linarith) (sub_nonneg.mpr hy)
  have h3 := mul_le_mul_of_nonneg_right (show a+b+c ≤ 117/25 by linarith) (sub_nonneg.mpr hz)
  have h4 := mul_le_mul_of_nonneg_right hs hw
  linarith only [h1,h2,h3,h4,hs,hv,hx,hy,hz,hw]

end OpenQuantumProblem15.Band

#print axioms OpenQuantumProblem15.Band.cubic_drop
#print axioms OpenQuantumProblem15.Band.reciprocal_range
#print axioms OpenQuantumProblem15.Band.cutoff
#print axioms OpenQuantumProblem15.Band.rank_four_support
