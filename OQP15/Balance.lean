module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.Pair

@[expose] public section

namespace OpenQuantumProblem15.Balance

theorem aggregate (a b : ℝ) (x y : ℂ) (ha : 0 < a) (hb : 0 < b)
    (h : (b:ℂ)*x=(a:ℂ)*y) :
    Complex.normSq x/a + Complex.normSq y/b = Complex.normSq (x+y)/(a+b) := by
  have E : Complex.normSq ((b:ℂ)*x-(a:ℂ)*y) = 0 := by rw [h,sub_self,map_zero]
  simp [Complex.normSq_apply] at E ⊢
  field_simp
  nlinarith only [E]

theorem rank_budget (A B g t s u : ℝ) (hg : 0 < g) (ht : 0 < t)
    (h : A/g + B/t ≤ s) (hu : 0 ≤ u) :
    (A*t+B*g)*u ≤ s*g*t*u := by
  field_simp at h
  exact mul_le_mul_of_nonneg_right (by linarith) hu

theorem bottom (c w u v r : ℝ) (hc : 0 < c) (hr : 0 < r)
    (hd : r*u*(c+w)=c^2-v*w) :
    (u+v/r)/c * r*w + r*u = c := by
  field_simp
  linarith

theorem other (c w u v r : ℝ) (hc : 0 < c) (hr : 0 < r) (hu : 0 < u)
    (hw : 0 ≤ w) (hd : r*u*(c+w)=c^2-v*w)
    (hk : 0 ≤ c^4-c^2*(u+v)*w-(c^2+2*c*w)*u*v) :
    (u+v/r)/c * w + v/r ≤ c := by
  field_simp
  apply le_of_mul_le_mul_right _ (show 0 < u*(c+w) by positivity)
  linarith only [hk,congrArg (fun z : ℝ => (c^2-u*w)*z) hd]

theorem weight_identity (c w u v r : ℝ) (hc : 0 < c) (hr : 0 < r)
    (hd : r*u*(c+w)=c^2-v*w) :
    ((u+v/r)/c)*(r*((c+w)*r-w)) = (u+v+c)*r-c := by
  field_simp
  linarith only [congrArg (fun z : ℝ => (r-1)*z) hd]

theorem transposed (q w r g t s : ℝ) (ht : 0 < t) (hd : 0 < s*t-(w-r))
    (hq : q ≤ s*t) (he : g*(s*t-(w-r))=(q-w+r)*t) : g ≤ t := by
  apply le_of_mul_le_mul_right _ hd
  nlinarith only [he,mul_le_mul_of_nonneg_right hq ht.le]

theorem schur_loss (c t w r D g : ℝ) (h : 0 < c-t-D*r) :
    c-g-D*(w-r) - D^2*r*(w-r)/(c-t-D*r) =
      c-g-D*(w-r)*(c-t)/(c-t-D*r) := by
  field_simp
  ring

theorem root_identity (c g h : ℝ) :
    4*(1-g)^2*(c-g)*(c-g-h)-(1-2*g-g*(2*c-2*g-h))^2 =
    (1-2*g)*(4*c^2-1-2*g*(2*c-1)-(4*c-2*g)*h)-g^2*h^2 := by ring

theorem trace_bound (c g h : ℝ) (ha : 0 < c-g) (hb : 0 < c-g-h)
    (hg : g ≤ 1) (hf : 0 ≤
      (1-2*g)*(4*c^2-1-2*g*(2*c-1)-(4*c-2*g)*h)-g^2*h^2) :
    (1-g)*(2-(Real.sqrt (c-g)+Real.sqrt (c-g-h))^2/(1+(c-g)+(c-g-h))) ≤ 1 := by
  have a := Real.sq_sqrt ha.le
  have b := Real.sq_sqrt hb.le
  rw [← root_identity] at hf
  have E : 1-2*g-g*(2*c-2*g-h) ≤ 2*(1-g)*Real.sqrt (c-g)*Real.sqrt (c-g-h) := by
    apply le_of_sq_le_sq _ (by have := sub_nonneg.mpr hg; positivity)
    rw [mul_pow,mul_pow,mul_pow,a,b]
    linarith
  have hd : 0 < 1+(c-g)+(c-g-h) := by linarith
  field_simp
  linarith only [E,congrArg (fun z : ℝ => (1-g)*z) a,congrArg (fun z : ℝ => (1-g)*z) b]

theorem window (a b x : ℝ) (hab : -(143/200:ℝ) ≤ a+b)
    (hx : 0 ≤ x) (h : x ≤ 200/143) : 0 ≤ 1+x*(a+b) := by
  nlinarith

theorem midpoint (a b : ℝ) (ha : a ≤ -41/100) (hb : b ≤ -33/100)
    (h : -(143/200:ℝ) ≤ a+b) : False := by linarith

theorem spectral_prefix (a b s t u : ℝ) (ha : -(1/2:ℝ) ≤ a)
    (hab : -(143/200:ℝ) ≤ a+b) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hu : s/2+143/200*t ≤ u) : 0 ≤ u+(s+t)*a+t*b := by
  nlinarith only [hu,mul_le_mul_of_nonneg_left ha hs,mul_le_mul_of_nonneg_left hab ht]

end OpenQuantumProblem15.Balance
