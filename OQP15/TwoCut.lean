module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.SchmidtTwo

@[expose] public section

namespace OpenQuantumProblem15.Dense

theorem pair_bound (a b c d e f g h i : ℝ)
    (ht : a+b+c+d+e+f+g+h+i = 1)
    (hq : a^2+b^2+c^2+d^2+e^2+f^2+g^2+h^2+i^2 ≤ 1)
    (ha : -1/2 ≤ a) (hh : h ≤ i)
    (hy : 0 ≤ 3*b+g+h+i)
    (hp : 0 ≤ h+a+(i-a)*(1+2*a)) :
    -883/1000 < a+b := by
  by_contra! h0
  have K : i < 55/100 := by
    by_contra! hk
    linarith only [hk,h0,ht,hq,ha,hy,sq_nonneg (a+883/2000),sq_nonneg (b+883/2000),
      sq_nonneg (c-733/4000),sq_nonneg (d-733/4000),sq_nonneg (e-733/4000),
      sq_nonneg (f-733/4000),sq_nonneg (g-599/2000),sq_nonneg (h-599/2000),
      sq_nonneg (i-55/100)]
  have H : 0 ≤ h+31/10*a+21/20 := by
    linarith only [hp,mul_nonneg (show 0 ≤ 21/20-(i-a) by linarith)
      (show 0 ≤ 1+2*a by linarith)]
  linarith only [h0,ht,hq,hh,hy,H,sq_nonneg (886*a+2121/5),sq_nonneg (886*b+357),
    sq_nonneg (886*c-148),sq_nonneg (886*d-148),sq_nonneg (886*e-148),
    sq_nonneg (886*f-148),sq_nonneg (886*g-313),sq_nonneg (886*h-382),
    sq_nonneg (886*i-382)]

theorem pair_support (a b x : ℝ) (hb : -883/1000 < a+b)
    (hx : 0 ≤ x) (hu : x ≤ 1000/883) : 0 < 1+x*(a+b) := by
  rcases hx.eq_or_lt with h|h
  · rw [← h]
    norm_num
  linarith only [mul_lt_mul_of_pos_left hb h,hu]

end OpenQuantumProblem15.Dense
