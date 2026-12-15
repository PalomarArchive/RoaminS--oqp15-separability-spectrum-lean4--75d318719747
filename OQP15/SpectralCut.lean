module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.Dense

@[expose] public section

namespace OpenQuantumProblem15.Dense

theorem coarse_bound (c g e : ℝ) (hc : 325/1000 ≤ c)
    (he : 0 ≤ e) (h : e ≤ 248/100000) (hg : 2*c^2*g ≤ 3*e^2) :
    g < 88/1000000 := by
  by_contra! h0
  linarith only [hg,mul_le_mul (show (325/1000 : ℝ)^2 ≤ c^2 by nlinarith)
    h0 (by norm_num) (sq_nonneg c),
    mul_le_mul h h he (by norm_num : (0:ℝ) ≤ 248/100000)]

theorem refine_cross (x t g : ℝ) (ht : 0 ≤ t)
    (hh : (1379/10000 : ℝ)^2 ≤ (382/100000)^2+t^2+g)
    (hg : g ≤ 88/1000000) (hx : 4*x*t ≤ 248/100000) :
    x < 52/10000 := by
  have K : 12/100 < t := by
    by_contra! h0
    nlinarith
  by_contra! h1
  nlinarith

theorem force_large (c u v y z : ℝ) (hc : 408/1000 ≤ c)
    (h : c ≤ 1/2 → 539/1000 ≤ u ∧ 126/1000 ≤ v ∧ 192/1000 ≤ y ∧
      195/1000 ≤ z ∧ u^2+v^2+y^2+z^2 ≤ (1-c)^2) :
    1/2 < c := by
  by_contra! h0
  obtain ⟨hu,hv,hy,hz,hq⟩ := h h0
  nlinarith

theorem spectral_cut (a b c g e : ℝ)
    (ha : 413/1000 ≤ a) (hc : 545/1000 ≤ c)
    (he : 0 ≤ e) (h : e ≤ 248/100000) (hg : 2*c^2*g ≤ 3*e^2)
    (hs : (a-b)*(a-234/1000) ≤ g) :
    a-b < 4/22375 := by
  have K : g < 32/1000000 := by
    by_contra! h0
    linarith only [hg,mul_le_mul (show (545/1000 : ℝ)^2 ≤ c^2 by nlinarith)
      h0 (by norm_num) (sq_nonneg c),
      mul_le_mul h h he (by norm_num : (0:ℝ) ≤ 248/100000)]
  by_contra! h0
  linarith only [hs,K,mul_le_mul h0 (show 179/1000 ≤ a-234/1000 by linarith)
    (by norm_num) (by linarith : 0 ≤ a-b)]

theorem residual_excluded (a b c g e : ℝ)
    (ha : 413/1000 ≤ a) (hc : 545/1000 ≤ c)
    (he : 0 ≤ e) (h : e ≤ 248/100000) (hg : 2*c^2*g ≤ 3*e^2)
    (hs : (a-b)*(a-234/1000) ≤ g)
    (hw : 71013/162400000 - 2/10000000 ≤ a-b) : False := by
  linarith only [hw,spectral_cut a b c g e ha hc he h hg hs]

end OpenQuantumProblem15.Dense
