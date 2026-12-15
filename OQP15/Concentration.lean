module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TwoCut

@[expose] public section

namespace OpenQuantumProblem15.Dense

theorem column_loss (a u s : ℝ)
    (ha : 5/12 ≤ a) (hu : 0 ≤ u) (hs : s ≤ 1) (ha' : a ≤ 1/2) :
    (1-2*a-u^2)/2 ≤ (2-4*a)*(a-s*u) := by
  linarith only [sq_nonneg (u-2*(1-2*a)),
    mul_nonneg (show 0 ≤ 1-2*a by linarith) (show 0 ≤ 12*a-5 by linarith),
    mul_nonneg (show 0 ≤ 2-4*a by linarith) (mul_nonneg (sub_nonneg.mpr hs) hu)]

theorem concentration (a u s α R C : ℝ)
    (ha : 5/12 ≤ a) (hu : 0 ≤ u) (hs : s ≤ 1) (ha' : a ≤ 1/2)
    (hr : 0 ≤ R) (hc : 0 ≤ C) (hα : a ≤ α) (hn : 2*α+u^2 ≤ 1)
    (hw : a ≤ α-α*R-(α-s*u)*C) :
    (2*R+C ≤ 2-4*a) ∨ (α-s*u ≤ 0) := by
  by_cases hk : α-s*u ≤ 0
  · exact Or.inr hk
  left
  by_contra! h
  have H := column_loss a u s ha hu hs ha'
  rcases le_total (α/2) (α-s*u) with h1|h1
  · linarith only [hw,mul_le_mul_of_nonneg_right h1 hc,
      mul_lt_mul_of_pos_left h (show 0 < α/2 by linarith),
      mul_nonneg (show 0 ≤ a by linarith) (show 0 ≤ 1-2*α by nlinarith)]
  · linarith only [hw,mul_le_mul_of_nonneg_right h1 hr,H,hn,
      mul_lt_mul_of_pos_left h (lt_of_not_ge hk),
      mul_nonneg (show 0 ≤ 2-4*a by linarith) (sub_nonneg.mpr hα)]

theorem five_small (a b p z r t : ℝ)
    (hn : a^2+b^2+p^2+z^2+r^2+4*t^2 ≤ 1)
    (ht : 4*t+p+z+r = 1+a+b)
    (hb : b ≤ z) (hc : 2*b ≤ p+r)
    (hk : p^2+4*t^2+4*a ≤ 2) :
    a+b < 4321/5000 := by
  by_contra! h
  linarith only [h,hn,ht,hb,hc,hk,sq_nonneg (2*a-9/10),
    sq_nonneg (2*b-86/100),sq_nonneg (274*p-97),sq_nonneg (2*z-84/100),
    sq_nonneg (2*r-97/100),sq_nonneg (1096*t-168)]

theorem top_three (a b p z r t : ℝ)
    (hn : a^2+b^2+p^2+z^2+r^2+4*t^2 ≤ 1)
    (ht : 4*t+p+z+r = 1+a+b)
    (hb : b ≤ z) (hc : 2*b ≤ p+r)
    (hs : 4321/5000 ≤ a+b) :
    44/100 < a := by
  by_contra! h
  linarith only [hn,ht,hb,hc,hs,h,sq_nonneg (a-44/100),sq_nonneg (b-2121/5000),
    sq_nonneg (p-2121/5000),sq_nonneg (z-2121/5000),
    sq_nonneg (r-2121/5000),sq_nonneg (t-1479/10000)]

theorem large_seventh (a b p z r t : ℝ)
    (hn : a^2+b^2+p^2+z^2+r^2+4*t^2 ≤ 1)
    (ht : 4*t+p+z+r = 1+a+b)
    (ha : 44/100 < a)
    (hk : b^2+4*t^2+4*a ≤ 2) :
    a+b < 4321/5000 := by
  by_contra! h
  have H : 4*t < 492/1000 := by
    by_contra! h0
    linarith only [h,h0,ha,hk,sq_nonneg (b-2121/5000),sq_nonneg (t-123/1000)]
  linarith only [hn,ht,h,H,sq_nonneg (a-4321/10000),sq_nonneg (b-4321/10000),
    sq_nonneg (p-457/1000),sq_nonneg (z-457/1000),sq_nonneg (r-457/1000),
    sq_nonneg t]

theorem two_sum (a b p z r t : ℝ)
    (hn : a^2+b^2+p^2+z^2+r^2+4*t^2 ≤ 1)
    (ht : 4*t+p+z+r = 1+a+b)
    (hb : b ≤ z) (hc : 2*b ≤ p+r)
    (hky : 44/100 < a →
        (p^2+4*t^2+4*a ≤ 2 ∨ b^2+4*t^2+4*a ≤ 2 ∨ 2*b^2+4*a ≤ 2)) :
    a+b < 4321/5000 := by
  by_contra! h
  have ha := top_three a b p z r t hn ht hb hc h
  rcases hky ha with k|k|k
  · exact (not_lt.mpr h) (five_small a b p z r t hn ht hb hc k)
  · exact (not_lt.mpr h) (large_seventh a b p z r t hn ht ha k)
  · linarith only [k,h,ha,sq_nonneg (b-2121/5000)]

theorem two_level_margin (a b p z r t x : ℝ)
    (hn : a^2+b^2+p^2+z^2+r^2+4*t^2 ≤ 1)
    (ht : 4*t+p+z+r = 1+a+b)
    (hb : b ≤ z) (hc : 2*b ≤ p+r)
    (hky : 44/100 < a →
        (p^2+4*t^2+4*a ≤ 2 ∨ b^2+4*t^2+4*a ≤ 2 ∨ 2*b^2+4*a ≤ 2))
    (hx : 0 ≤ x) (hu : x ≤ 5000/4321) :
    0 < 1-x*(a+b) := by
  rcases hx.eq_or_lt with h|h
  · rw [← h]
    norm_num
  linarith only [hu,mul_lt_mul_of_pos_left (two_sum a b p z r t hn ht hb hc hky) h]

end OpenQuantumProblem15.Dense
