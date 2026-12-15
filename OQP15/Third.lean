module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.Tube

@[expose] public section

namespace OpenQuantumProblem15.Third

theorem variance (c : ℝ) (hc : 413/1000 ≤ c) (hu : c ≤ 531/1000)
    (he : (c-4079/10000)*(5349/10000-c) ≤ (21/1000)^2) : False := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hu)]

theorem singular (x t : ℝ) (ht : 0 ≤ t)
    (hs : (x^2-t^2)*(x-2355/10000) ≤ x*(1947/1000000))
    (d b : ℝ) (hd : d ≤ x) (hb : 2355/10000 < d) (hp : 0 < b)
    (h : d*(1947/1000000) < (d^2-b^2)*(d-2355/10000)) :
    b < t := by
  by_contra! hbt
  have E : x*(d-2355/10000) ≤ d*(x-2355/10000) := by linarith
  have F : 0 < x-2355/10000 := by linarith
  have G : d^2-b^2 ≤ x^2-t^2 := by nlinarith
  have A := mul_le_mul_of_nonneg_right hs (show 0 ≤ d-2355/10000 by linarith)
  have B := mul_lt_mul_of_pos_right h F
  have C := mul_le_mul_of_nonneg_right G
    (mul_nonneg F.le (show 0 ≤ d-2355/10000 by linarith))
  linarith

theorem two_values (x y t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hx : 3937/10000 ≤ x) (hy : 3111/10000 ≤ y)
    (hs : (x^2-t^2)*(x-2355/10000) ≤ x*(1947/1000000))
    (hr : (y^2-u^2)*(y-2355/10000) ≤ y*(1947/1000000)) :
    38745/100000 < t ∧ 2979/10000 < u :=
  ⟨singular x t ht hs _ _ hx (by norm_num) (by norm_num) (by norm_num),
   singular y u hu hr _ _ hy (by norm_num) (by norm_num) (by norm_num)⟩

theorem compression (t u c h s : ℝ) (ht : 38745/100000 < t) (hu : 2979/10000 < u)
    (hc : 0 < c) (hc' : c ≤ 535/1000) (hs : s ≤ 375/10000)
    (he : c*h ≤ c*(1-c+s/2) - (t^2+u^2+t*u)) :
    h < -1784/10000 := by
  apply lt_of_mul_lt_mul_left _ hc.le
  nlinarith [mul_le_mul_of_nonneg_left hs hc.le,
    mul_pos (sub_pos.mpr ht) (sub_pos.mpr hu),sq_nonneg (c-535/1000)]

theorem negative_three (s u h K : ℝ) (hs : s ≤ 375/10000)
    (hu : 2979/10000 < u) (hh : h < -1784/10000) (hk : K ≤ 1947/1000000) :
    K/2 < (u-s/2-1682/10000)*(-h-1682/10000) := by
  nlinarith [mul_nonneg
    (show 0 ≤ u-s/2-(2979/10000-375/20000) by linarith)
    (show 0 ≤ -h-1784/10000 by linarith)]

end OpenQuantumProblem15.Third
