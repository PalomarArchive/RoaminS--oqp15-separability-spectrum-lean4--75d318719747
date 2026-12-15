module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleEnvelope

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Triangle

theorem interpolate (p t b k : ℝ) (hp : 2365/10000 < p) (ht : 0 ≤ t) 
    (hu : (p^2-t^2)*(p-2365/10000) ≤ p*k)
    (hm : 0 < (p^2-b^2)*(p-2365/10000) - p*k) : b < t := by
  by_contra! h
  have hh : t^2 ≤ b^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hp.le),hu,hm]

theorem compression (t u c h s a b R S : ℝ) (hc : 0 < c) (hc' : c ≤ R)
    (hR : R ≤ 551/1000) (ha : 387/1000 ≤ a) (hb : 274/1000 ≤ b)
    (ht : a < t) (hu : b < u) (hs : s < S)
    (he : c*h ≤ c*(1-c+s/2) - (t^2+u^2+t*u)) :
    R*h ≤ (1-R+S/2)*R - (a^2+b^2+a*b) := by
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have h0 := hc.le.trans hc'
  have h1 : a^2+b^2+a*b ≤ t^2+u^2+t*u := by
    nlinarith [mul_le_mul ht.le hu.le hb0 (ha0.trans ht.le)]
  have h2 : c*R ≤ a^2+b^2+a*b := by
    nlinarith [mul_le_mul_of_nonneg_right hc' h0,
      mul_le_mul ha hb (by norm_num) ha0]
  have h3 := mul_nonneg (sub_nonneg.mpr hc') (sub_nonneg.mpr h2)
  apply le_of_mul_le_mul_left _ hc
  linarith only [mul_le_mul_of_nonneg_left he h0, mul_le_mul_of_nonneg_left h1 h0,
    h3,mul_le_mul_of_nonneg_left hs.le (mul_nonneg hc.le h0)]

set_option maxHeartbeats 1500000 in
theorem flow (x y z s c t u h : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ht : x+y+z=1) (hs : s ≤ 47/1000) (hc : 0 < c) (hr : c ≤ big x y z)
    (ht0 : 0 ≤ t) (hu0 : 0 ≤ u)
    (hs' : s*(1-s) ≤ err x y z + 3*leak x y z/2)
    (h1 : let p := -bary x y z (0,0)-1/100000
          (p^2-t^2)*(p-2365/10000) ≤ p*leak x y z)
    (h2 : let p := -bary x y z (0,1)-1/100000
          (p^2-u^2)*(p-2365/10000) ≤ p*leak x y z)
    (he : c*h ≤ c*(1-c+s/2) - (t^2+u^2+t*u)) :
    0 < u-s/2-third x y z ∧
    leak x y z/2 < (-h-third x y z)*(u-s/2-third x y z) := by
  have hp : 2365/10000 < -bary x y z (0,0)-1/100000 := by
    norm_num [bary,contactCornerW5,contactCornerV7,contactCornerV8]
    linarith
  have hq : 2365/10000 < -bary x y z (0,1)-1/100000 := by
    norm_num [bary,contactCornerW5,contactCornerV7,contactCornerV8]
    linarith
  have ha : 387/1000 ≤ first x y z := by unfold first; linarith
  have hb : 274/1000 ≤ second x y z := by unfold second; linarith
  have hR : big x y z ≤ 551/1000 := by
    norm_num [big,bary,contactCornerW5,contactCornerV7,contactCornerV8]
    linarith
  have hg : third x y z ≤ 21/100 := by
    norm_num [third,bary,contactCornerW5,contactCornerV7,contactCornerV8]
    linarith
  have hS : cap x y z ≤ 4/100 := by unfold cap; linarith
  have hss : s < cap x y z := by
    by_contra! hk
    have hh := mul_nonneg (sub_nonneg.mpr hk)
      (show 0 ≤ 1 - s - cap x y z by linarith only [hS,hs])
    linarith only [hs',hh,margin0 x y z hx hy hz ht]
  have hta := interpolate _ t (first x y z) (leak x y z) hp ht0 h1 (margin1 x y z hx hy hz ht)
  have hub := interpolate _ u (second x y z) (leak x y z) hq hu0 h2 (margin2 x y z hx hy hz ht)
  have hh : big x y z*h ≤ loss x y z :=
    compression _ _ _ _ _ _ _ _ _ hc hr hR ha hb hta hub hss he
  have hD : 0 < second x y z-cap x y z/2-third x y z := by linarith only [hb,hS,hg]
  have hM := margin3 x y z hx hy hz ht
  have hB := hc.trans_le hr
  have hL : 0 ≤ leak x y z := by unfold leak; positivity
  have hN : 0 < -loss x y z-third x y z*big x y z := by
    apply pos_of_mul_pos_left _ hD.le
    linarith only [hM,mul_nonneg hB.le hL]
  have hd : second x y z-cap x y z/2-third x y z ≤ u-s/2-third x y z := by
    linarith only [hub,hss]
  refine ⟨hD.trans_le hd,?_⟩
  apply lt_of_mul_lt_mul_left _ hB.le
  have hu := mul_le_mul_of_nonneg_left hd hN.le
  have hv := mul_le_mul_of_nonneg_right hh (hD.trans_le hd).le
  linarith only [hM,hu,hv]

end Triangle
end OpenQuantumProblem15
