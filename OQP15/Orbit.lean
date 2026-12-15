module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.Balance

@[expose] public section

namespace OpenQuantumProblem15.Orbit

theorem affine_loss (x K L N J e A B : ℝ)
    (hL : 0 < L)
    (hs : 0 < A+B) (ha : A^2=N) (hb : B^2=N-J*K/L)
    (hd : 0 < N-J*x) (he : e*(N-J*x) ≤ x*(K-L*x)) :
    e ≤ K^2/(L*(A+B)^2) := by
  have E : K^2*(N-J*x)-x*(K-L*x)*L*(A+B)^2 =
      (A*(K-L*x)-B*L*x)^2 := by
    have hh := (eq_div_iff hL.ne').mp (show N-B^2=J*K/L by linarith)
    linear_combination -K*(K-L*x)*ha + K*x*hh
  apply (le_div_iff₀ (by positivity : 0 < L*(A+B)^2)).mpr
  apply le_of_mul_le_mul_right _ hd
  linarith only [E,sq_nonneg (A*(K-L*x)-B*L*x),
    mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ L*(A+B)^2)]

theorem defect_identity (w r a n : ℝ) :
    let z := 1-w+a-n
    (1/4:ℝ)*(1/2-z*r)-z*(w-r)/2 =
      ((1/2-w)^2-a*w+w*n)*(1/2-z*r)+z*r*(1/2-z*w) := by
  dsimp
  ring

theorem defect_step (d r z y : ℝ) (hd : 0 ≤ d)
    (hr : 0 ≤ r) (hy : 0 ≤ y) (hz : y ≤ z) (hp : 0 < 1-2*z*r) :
    d*(z-y) ≤ d*z/(1-2*z*r) - d*y/(1-2*y*r) := by
  have hq : 0 < 1-2*y*r := by nlinarith
  have hm : (1-2*z*r)*(1-2*y*r) ≤ 1 :=
    calc
      _ ≤ 1*(1-2*y*r) := mul_le_mul_of_nonneg_right (by nlinarith) hq.le
      _ ≤ 1 := by nlinarith
  rw [div_sub_div _ _ hp.ne' hq.ne',le_div_iff₀ (mul_pos hp hq)]
  linarith only [mul_le_mul_of_nonneg_left hm
      (mul_nonneg hd (sub_nonneg.mpr hz))]

theorem determinant_test (c h g b t : ℝ) (hc : 2*c^2=1) :
    (c-g)*(c-g-h)-(1-2*g)*(1/4-t^2)+g*(c-g-h*b) =
      1/4-c*h+(1-2*g)*t^2-g*(c-1/2-h+h*b) := by
  linarith

theorem bounded_quad (v k R J x X B : ℝ) (hx : 0 ≤ x) (hX : x ≤ X)
    (hk : k^2=J) (hv : 0 ≤ v*k)
    (h : (R-J)*X ≤ v*k)
    (he : v^2+2*v*k*X+(J-R)*X^2 ≤ R*B) :
    (v+k*x)^2 ≤ R*(B+x^2) := by
  have hm : 0 ≤ 2*v*k+(J-R)*(X+x) := by
    rcases le_total J R with a|a
    · nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr hX)]
    · nlinarith
  linarith only [he,mul_nonneg (sub_nonneg.mpr hX) hm,
    congrArg (fun z : ℝ => z*x^2) hk]

theorem combine (a k v t x R B : ℝ) (hr : 0 < R) (ha : 0 < R-a^2)
    (h : (v+k*x)^2 ≤ (R-a^2)*(B+x^2)) :
    (a*t+v+k*x)^2 ≤ R*(B+x^2+t^2) := by
  apply le_of_mul_le_mul_left _ ha
  linarith only [mul_le_mul_of_nonneg_left h hr.le,
      sq_nonneg ((R-a^2)*t-a*(v+k*x))]

theorem endpoint (a b c x : ℝ) (hc : 0 < c) (hs : 2*c^2=1)
    (hx : 0 ≤ x) (h : x^2 ≤ 2) (hab : -c ≤ a+b) :
    0 ≤ 1+x*(a+b) := by
  have hi : (x*c)^2 ≤ 1 := by
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg c)]
  nlinarith [mul_le_mul_of_nonneg_left hab hx]

end OpenQuantumProblem15.Orbit
