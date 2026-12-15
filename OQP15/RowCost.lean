module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.Pair

@[expose] public section

namespace OpenQuantumProblem15.RowCost

theorem cross (x y w r h u p : ℝ)
    (hx : x^2=(w-r)*h) (hy : y^2=r*(u-h)) (hr : 3*r ≤ w) (hp : h ≤ p) :
    (x+y)^2 ≤ 3/2*(w-3*r)*p+3*r*u := by
  nlinarith only [hx,hy,sq_nonneg (x-2*y),mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hp)]

theorem denominator (c w q v : ℝ) :
    c*(v*((c+w)*v-w))-v*((q+c)*v-c)*w = v^2*(c^2-q*w) := by ring

theorem improved (c w v D H L R : ℝ)
    (hc : 0 < c) (hR : 0 < R)
    (hd : 0 < c-v*D*w) (hh : c*H-v*L*w=v^2*R)
    (hD : D*H ≤ L) :
    v^2*D/(c-v*D*w) ≤ L/R := by
  rw [div_le_div_iff₀ hd hR]
  linarith only [congrArg (fun z : ℝ => D*z) hh,mul_le_mul_of_nonneg_left hD hc.le]

theorem refined_lower (u c v m R L w r p : ℝ)
    (hR : 0 < R) (hL : 0 ≤ L)
    (hs : c-v*u ≤ L/R*m)
    (he : m ≤ 3/2*(w-3*r)*p+3*r*u) :
    c*R-3/2*L*(w-3*r)*p ≤ u*(v*R+3*r*L) := by
  rw [div_mul_eq_mul_div,le_div_iff₀ hR] at hs
  linarith only [hs,mul_le_mul_of_nonneg_left he hL]

theorem upper (q u v c A N : ℝ) (hv : 0 < v) (hv1 : v ≤ 1) (hc : 0 < c)
    (hN : 0 < N) (hu : v=1 ∨ A ≤ u*N) :
    (u+(q-u)/v)/c ≤ (q*N-(1-v)*A)/(c*v*N) := by
  field_simp
  rcases hu with e|e
  · subst v
    linarith
  · linarith only [mul_le_mul_of_nonneg_left e (sub_nonneg.mpr hv1)]

theorem row_product (q : ℝ) : q*(1-q) ≤ 1/4 := by
  nlinarith [sq_nonneg (q-1/2)]

theorem pencil (q a b c : ℝ) (h : 2*c^2=1) (hc : 0 < c)
    (hab : a+b=1) :
    q*(1-q)/c+a*b/c ≤ c := by
  rw [← add_div,div_le_iff₀ hc]
  have H := row_product a
  rw [show 1-a=b by linarith] at H
  nlinarith only [H,row_product q,h]

theorem rank_two (a b x : ℝ) (hab : -(713/1000:ℝ) ≤ a+b)
    (hx : 0 ≤ x) (h : x ≤ 1000/713) : 0 ≤ 1+x*(a+b) := by
  nlinarith

theorem prefix_cut (a b s t u : ℝ) (ha : -(1/2:ℝ) ≤ a)
    (hab : -(713/1000:ℝ) ≤ a+b) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hu : s/2+713/1000*t ≤ u) : 0 ≤ u+(s+t)*a+t*b := by
  nlinarith only [hu,mul_le_mul_of_nonneg_left ha hs,mul_le_mul_of_nonneg_left hab ht]

end OpenQuantumProblem15.RowCost
