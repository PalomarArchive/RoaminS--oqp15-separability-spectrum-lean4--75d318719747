module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.Orbit

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitSOS

theorem young (a t s u A : ℝ) (ha : a^2 ≤ u) (hp : 0 < A) :
    2*s*a*t ≤ A*t^2+(u/A)*s^2 := by
  apply le_of_mul_le_mul_left _ hp
  have he : A*(u/A) = u := mul_div_cancel₀ _ hp.ne'
  linarith only [sq_nonneg (A*t-s*a),mul_le_mul_of_nonneg_right ha (sq_nonneg s),
    congrArg (fun q : ℝ => q*s^2) he]

theorem weighted (a b t x v m u j A Y : ℝ)
    (ha : a^2 ≤ u) (hb : b^2 ≤ j) (hA : 0 < A) (hY : 0 < Y)
    (hm : 0 < m) (hs : u/A+j/Y+m ≤ 1) :
    m*((a*t+b*x+v)^2-A*t^2-Y*x^2) ≤ v^2 := by
  let z := a*t+b*x+v
  have hz : z^2 - A*t^2 - Y*x^2 ≤ 2*z*v - m*z^2 := by
    have e : 2*z^2 = 2*z*a*t+2*z*b*x+2*z*v := by unfold z; ring
    linarith only [e,young a t z u A ha hA,young b x z j Y hb hY,
      mul_le_mul_of_nonneg_right hs (sq_nonneg z)]
  change m*(z^2-A*t^2-Y*x^2) ≤ v^2
  linarith only [mul_le_mul_of_nonneg_left hz hm.le,sq_nonneg (m*z-v)]

theorem affine_strict (m c R d L H g : ℝ) (hl : L ≤ g) (hh : g ≤ H)
    (hL : c*L < m*(d+R*L)) (hH : c*H < m*(d+R*H)) :
    c*g < m*(d+R*g) := by
  rcases le_total c (m*R) with h|h
  · linarith only [hL,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hl)]
  · linarith only [hH,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hh)]

theorem rectangle (a b v t x g u j A Y m c R U B tl th xl xh gl gh : ℝ)
    (ha : a^2 ≤ u) (hb : b^2 ≤ j) (hv : v^2 ≤ c*g)
    (hA : 0 < A) (hY : 0 < Y) (hm : 0 < m) (hs : u/A+j/Y+m ≤ 1)
    (ht : tl ≤ t^2) (ht' : t^2 ≤ th) (hx : xl ≤ x^2) (hx' : x^2 ≤ xh)
    (hg : gl ≤ g) (hg' : g ≤ gh)
    (hL : c*gl < m*(R*B + min ((R-A)*tl) ((R-A)*th) +
      min ((U-Y)*xl) ((U-Y)*xh) + R*gl))
    (hH : c*gh < m*(R*B + min ((R-A)*tl) ((R-A)*th) +
      min ((U-Y)*xl) ((U-Y)*xh) + R*gh)) :
    (a*t+b*x+v)^2 < R*(B+g+t^2)+U*x^2 := by
  have aux (k l y h : ℝ) (h1 : l ≤ y) (h2 : y ≤ h) :
      min (k*l) (k*h) ≤ k*y := by
    rcases le_total 0 k with hk|hk
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left h1 hk)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left h2 hk)
  apply lt_of_mul_lt_mul_left _ hm.le
  linarith only [weighted a b t x v m u j A Y ha hb hA hY hm hs,hv,
    affine_strict _ _ _ _ _ _ _ hg hg' hL hH,
    mul_le_mul_of_nonneg_left (aux (R-A) _ _ _ ht ht') hm.le,
    mul_le_mul_of_nonneg_left (aux (U-Y) _ _ _ hx hx') hm.le]

theorem column (p b x y C : ℝ) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hy : 0 ≤ y) (hx : y ≤ x) (hc : C ≤ b^2) :
    (p+b*y)^2-C*y^2 ≤ (p+b*x)^2-C*x^2 := by
  have h : 0 ≤ x-y := sub_nonneg.mpr hx
  have h' : 0 ≤ x+y := by linarith
  linarith only [mul_nonneg (sub_nonneg.mpr hc) (mul_nonneg h h'),
    mul_nonneg (mul_nonneg hp hb) h]

theorem corrected (w r a n : ℝ) :
    let z := 1-w+a-n
    (1/4:ℝ)*(1-2*z*r)-z*(w-r) =
      ((1/2-w)^2-a*w)*(1-2*z*r)+(z+n)*r*(1-2*z*w)+(w-r)*n := by
  dsimp
  ring

theorem secant (w r a n v : ℝ) (hr : 0 ≤ r) (hd : r ≤ w) (hn : n ≤ v)
    (hz : 0 ≤ 1-w+a-v) (hp : 0 < 1-2*(1-w+a-n)*r) :
    let z := 1-w+a-n
    let y := 1-w+a-v
    (1/2-w)^2-a*w + (z+n)*r*(1-2*z*w)/(1-2*z*r) + (w-r)*v/(1-2*z*r) ≤
      1/4-y*(w-r)/(1-2*y*r) := by
  dsimp
  have hq : 0 < 1-2*(1-w+a-v)*r := by nlinarith
  have hu : 0 < 1-2*r*(1-w+a-v) := by linarith
  field_simp
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hn))
    (mul_nonneg hz hr)]

end OrbitSOS
end OpenQuantumProblem15
