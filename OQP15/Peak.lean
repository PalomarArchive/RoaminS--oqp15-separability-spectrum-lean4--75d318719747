module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.Concentration

@[expose] public section

namespace OpenQuantumProblem15.Dense

theorem weighted_square (u w : ℝ) (hu : 0 ≤ u) (hv : u ≤ 1) :
    w/2-u/24-(1-u)/8 ≤ (u+1/2)*w^2 := by
  linarith only [mul_nonneg hu (sq_nonneg (6*w-1)),
    mul_nonneg (sub_nonneg.mpr hv) (sq_nonneg (2*w-1))]

theorem mass_cut (a b m r : ℝ) (ha : a ≤ 1/2) (hs : 855/1000 ≤ a+b)
    (hr : r ≤ 62/100) (hm : 0 ≤ m) (hd : b ≤ m*(b+r))
    (hk : 151/1000 + m*(b^2-1/12) ≤ 2-4*a) :
    392/1000 < b ∧ 38/100 < m := by
  have hb : 392/1000 < b := by
    have H : 355/1000 ≤ b := by linarith
    linarith only [hs,hk,mul_nonneg hm (show 0 ≤ b^2-1/12 by nlinarith)]
  refine ⟨hb,?_⟩
  by_contra! h
  linarith only [hb,hd,mul_le_mul_of_nonneg_left hr hm,
    mul_le_mul_of_nonneg_right h (show 0 ≤ b+62/100 by linarith)]

theorem norm_cut (a b p z r t e : ℝ)
    (hn : a^2+b^2+p^2+z^2+r^2+4*t^2 ≤ 1-e)
    (ht : 4*t+p+z+r = 1+a+b)
    (hb : b ≤ z) (hc : 2*b ≤ p+r)
    (hs : 855/1000 ≤ a+b)
    (hky : 437/1000 < a →
        (38/100*b^2+62/100*p^2+4*t^2+4*a ≤ 2 ∨ b^2+4*t^2+4*a ≤ 2)) :
    e < 203/10000 := by
  by_contra! he
  have ha : 437/1000 < a := by
    by_contra! h
    linarith only [hn,ht,hb,hc,hs,h,he,sq_nonneg (a-437/1000),
      sq_nonneg (b-418/1000),sq_nonneg (p-418/1000),sq_nonneg (z-418/1000),
      sq_nonneg (r-418/1000),sq_nonneg (t-601/4000)]
  rcases hky ha with k|k
  · linarith only [he,hs,hn,ht,hb,hc,k,sq_nonneg (2*a-89/100),
      sq_nonneg (2304*b-1020),sq_nonneg (2496*p-930),
      sq_nonneg (2*z-84/100),sq_nonneg (2*r-93/100),sq_nonneg (1120*t-164)]
  · have H : 4*t < 56/100 := by
      by_contra! h
      linarith only [hs,h,ha,k,sq_nonneg (b-418/1000),sq_nonneg (t-14/100)]
    linarith only [he,hn,ht,hs,H,sq_nonneg (a-855/2000),sq_nonneg (b-855/2000),
      sq_nonneg (p-43/100),sq_nonneg (z-43/100),sq_nonneg (r-43/100),
      sq_nonneg (t-14/100)]

theorem peak_floor (m s e : ℝ) (ht : 1/3 ≤ s)
    (hm : s-3*e ≤ m) (he : e ≤ 203/10000)
    (h : 2*m*(s-m) ≤ e) : 295/1000 < m := by
  by_contra! h0
  linarith only [h,he,mul_le_mul (show 272/1000 ≤ m by linarith)
    (show 1/3-295/1000 ≤ s-m by linarith) (by norm_num) (by linarith : 0 ≤ m)]

theorem coupling_bound (e c g : ℝ)
    (he : 0 ≤ e) (h : e ≤ 203/10000) (hc : 295/1000 ≤ c)
    (hg : 2*c^2*g^2 ≤ 3*e^2) : g^2 < (85/1000)^2 := by
  by_contra! hj
  linarith only [hg,mul_le_mul (show (295/1000:ℝ)^2 ≤ c^2 by nlinarith)
    hj (by norm_num) (sq_nonneg c),
    mul_le_mul h h he (by norm_num : (0:ℝ) ≤ 203/10000)]

theorem split_cut (a b e x t g k c : ℝ)
    (hb : 392/1000 ≤ b) (he : e ≤ 203/10000) (he' : 0 ≤ e)
    (hc : 295/1000 ≤ c) (hg : 2*c^2*g^2 ≤ 3*e^2)
    (hxt : 4*x*t ≤ e)
    (hs : t ≤ 8/100 → (b-8/100)*(b-353/1000) ≤ g^2)
    (hk : k^2 ≤ 2*g^2)
    (hf : x ≤ 64/1000 → (c ≤ 4/10 → a+b ≤ 708/1000+k) ∧
      (4/10 ≤ c → a+b ≤ 757/1000+k)) : a+b < 855/1000 := by
  have G := coupling_bound e c g he' he hc hg
  have ht : 8/100 < t := by
    by_contra! h
    nlinarith [hs h]
  have hx : x ≤ 64/1000 := by
    by_contra! h
    nlinarith
  rcases le_total c (4/10) with h|h
  · have H : k < 121/1000 := by
      by_contra! hh
      nlinarith
    linarith [(hf hx).1 h]
  · have H : k < 88/1000 := by
      by_contra! hh
      linarith only [mul_le_mul (show (4/10:ℝ)^2 ≤ c^2 by nlinarith)
        (show (88/1000:ℝ)^2 ≤ 2*g^2 by nlinarith)
        (by norm_num) (sq_nonneg c),hg,
        mul_le_mul he he he' (by norm_num : (0:ℝ) ≤ 203/10000)]
    linarith [(hf hx).2 h]

theorem uniform_support (a b x : ℝ) (h : a+b < 855/1000)
    (hx : 0 ≤ x) (hu : x ≤ 200/171) : 0 < 1-x*(a+b) := by
  rcases hx.eq_or_lt with hh|hh
  · rw [← hh]
    norm_num
  linarith only [hu,mul_lt_mul_of_pos_left h hh]

theorem support_v6 (a b p z r t e c m g x y k s : ℝ)
    (hn : a^2+b^2+p^2+z^2+r^2+4*t^2 ≤ 1-e)
    (ht : 4*t+p+z+r = 1+a+b)
    (hb : b ≤ z) (hc : 2*b ≤ p+r)
    (hky : 855/1000 ≤ a+b → 437/1000 < a →
        (38/100*b^2+62/100*p^2+4*t^2+4*a ≤ 2 ∨ b^2+4*t^2+4*a ≤ 2))
    (ha : a ≤ 1/2) (hr : 855/1000 ≤ a+b → r ≤ 62/100)
    (hm : 0 ≤ m) (hd : b ≤ m*(b+r))
    (hk : 855/1000 ≤ a+b → 437/1000 < a →
      151/1000 + m*(b^2-1/12) ≤ 2-4*a)
    (he : 0 ≤ e) (hpeak : e ≤ 203/10000 → 295/1000 ≤ c)
    (hg : 2*c^2*g^2 ≤ 3*e^2) (hxy : 4*x*y ≤ e)
    (hus : 295/1000 ≤ c → 392/1000 ≤ b → y ≤ 8/100 →
      (b-8/100)*(b-353/1000) ≤ g^2)
    (hK : k^2 ≤ 2*g^2)
    (hf : x ≤ 64/1000 → (c ≤ 4/10 → a+b ≤ 708/1000+k) ∧
      (4/10 ≤ c → a+b ≤ 757/1000+k))
    (hs : 0 ≤ s) (hu : s ≤ 200/171) :
    0 < 1-s*(a+b) := by
  apply uniform_support _ _ _ _ hs hu
  by_contra! h
  have B : 392/1000 ≤ b := by
    rcases le_or_gt a (437/1000) with h1|h1
    · linarith
    · exact (mass_cut a b m r ha h (hr h) hm hd (hk h h1)).1.le
  have E := (norm_cut a b p z r t e hn ht hb hc h (hky h)).le
  have H := hpeak E
  exact (not_lt.mpr h) (split_cut a b e x y g k c B E he H hg hxy (hus H B) hK hf)

end OpenQuantumProblem15.Dense
