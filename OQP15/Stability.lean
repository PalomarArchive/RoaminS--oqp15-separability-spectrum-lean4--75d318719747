module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Mathlib

@[expose] public section

namespace OpenQuantumProblem15.Stability

theorem pair_root (u v t : ℝ) (hs : 0 ≤ u+v) (hu : u ≤ 1) (hv : v ≤ 1)
    (ht : t^2 = (1-u)*(1-v)) :
    t ≤ 1-(u+v)/2-(u-v)^2/8 := by
  have H : t ≤ 1-(u+v)/2 := by
    by_contra! h
    linarith only [ht,sq_nonneg (u-v),
      mul_pos (sub_pos.mpr h) (show 0 < t+(1-(u+v)/2) by linarith)]
  have I : 0 ≤ u+v → t ≤ 1-(u+v)/2-(u-v)^2/8 := by
    intro h
    linarith only [ht,mul_nonneg (sub_nonneg.mpr H)
      (show 0 ≤ 2-(1-(u+v)/2+t) by linarith)]
  exact I hs

theorem three_pairs (u v w T : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h : u+v+v+w+w+u+2*(u*v+v*w+w*u)+((u-v)^2+(v-w)^2+(w-u)^2)/4 ≤ 2*T) :
    u+v+w+(u+v+w)^2/4 ≤ T := by
  linarith only [h, mul_nonneg hu hv, mul_nonneg hv hw, mul_nonneg hw hu]

theorem cubic (M E t d : ℝ)
    (hm : 0 ≤ M) (he : E ≤ 24*M)
    (hl : -(41/4)*E + 2*t ≤ 360*d)
    (hu : 360*d ≤ -(15/2)*E + 360*(1/2+2/38)*M) :
    t ≤ 133*M := by
  linarith

theorem deficit (M t r D : ℝ) (hm : M ≤ 1/1444) (ht : t ≤ 133*M)
    (hr : 9*(1-r)/4 ≤ t) (hd : 0 ≤ D)
    (hc : (r-1/2)*(r+2*D) ≤ 1/2) :
    D ≤ 95*M := by
  have hi : 959/1000 ≤ r := by linarith
  by_cases h : r ≤ 1
  · have H : D ≤ 8*(1-r)/5 := by
      by_contra! hD
      linarith only [hc,mul_pos (sub_pos.mpr hD) (show 0 < 2*r-1 by linarith),
        mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (8/5)*(2*r-1)-(r+1/2) by linarith)]
    linarith [show 0 ≤ M by linarith]
  · linarith only [h,hc,hd,mul_nonneg hd (sub_nonneg.mpr hi),sq_nonneg (r-1)]

theorem phase_near (a b c : ℝ) (ha : a ≤ 1) (hb : 0 ≤ b) (hbc : b ≤ c)
    (hc : c ≤ 1/10) (hs : a ≤ b+c)
    (hp : 0 ≤ -2*a+a^2+b^2+c^2+(a-b-c)^2/3) :
    a ≤ 17*c/100 := by
  by_cases h : a ≤ 0
  · linarith
  have H : 2*a-a^2 ≤ c/3 := by
    linarith only [hp,mul_nonneg hb (show 0 ≤ c-b by linarith),
      mul_nonneg (show 0 ≤ b+c-a by linarith) (show 0 ≤ 2*c-(b+c-a) by linarith),
      mul_nonneg (show 0 ≤ c by linarith) (show 0 ≤ 1/10-c by linarith),
      mul_nonneg (show 0 ≤ b+c-a by linarith) (show 0 ≤ 2*c-(b+c-a) by linarith),
      mul_nonneg (show 0 ≤ 2*c-(b+c-a) by linarith) (show 0 ≤ 2*c by linarith),
      mul_nonneg (show 0 ≤ c by linarith) (show 0 ≤ c-b by linarith)]
  have hi : a ≤ 1/30 := by
    linarith [mul_nonneg (le_of_not_ge h) (sub_nonneg.mpr ha)]
  linarith [mul_nonneg (le_of_not_ge h) (sub_nonneg.mpr hi)]

theorem trace_bound (a c B V D k : ℝ)
    (ha : a ≤ 17*c/100) (hc : 0 ≤ c) (hu : c ≤ 1/10)
    (hb : c-a ≤ B) (hB : B ≤ 3*c) (hv : V = B+max a 0) (hw : B+a ≤ 2*c)
    (hd : 0 ≤ D) (hm : D ≤ 11/20*V*(V+c))
    (hf : k+k^2/4 ≤ B+(2+a)*D) :
    k ≤ 7*B/5 := by
  have h0 : 0 ≤ B := by linarith
  have H : (2+a)*D ≤ 2*B/5+49*B^2/100 := by
    rcases le_total a 0 with h|h
    · rw [max_eq_right h] at hv
      rw [hv,add_zero] at hm
      linarith only [hm,mul_nonneg (neg_nonneg.mpr h) hd,
        mul_nonneg h0 (show 0 ≤ 3/10-B by linarith),mul_nonneg h0 (sub_nonneg.mpr hu),h0]
    · rw [max_eq_left h] at hv
      have h1 : V ≤ 121*B/100 := by linarith
      have h2 : V ≤ 2*c := by linarith
      have h3 : 0 ≤ V := by linarith
      linarith only [hm,mul_nonneg hc h0,mul_nonneg hd (show 0 ≤ 101/50-(2+a) by linarith),
        mul_nonneg h3 (sub_nonneg.mpr h2),mul_nonneg hc (sub_nonneg.mpr h1),
        mul_nonneg h0 (show 0 ≤ 2/5+49*B/100-81*c/20 by linarith)]
  by_contra! h
  linarith only [h,hf,H,mul_nonneg (sub_nonneg.mpr (le_of_lt h))
    (show 0 ≤ k+7*B/5 by linarith)]

theorem local_support (a b c k x y z w B : ℝ)
    (h0 : 0 ≤ B) (h3 : B ≤ 3/10) (hB : B=b+c-a)
    (ha : a ≤ 21*B/100) (hb : 0 ≤ b) (hc : c ≤ 1/10)
    (hk : k ≤ 7*B/5) (hx : y ≤ x) (hy : z ≤ y) (hz : w ≤ z) (hw : 0 ≤ w)
    (hs : (1+3*B/5)*x+(1-(3*B/5)^2)*y+(1-3*B/5)*z-(1-3*B/5)^2*w ≤
      3+2*(3*B/5)^2) :
    (2+a)*(1+x)+(2-b)*(1+y)+(2-c)*(1+z)+k*(1+w) ≤ 9+x+y+z+w := by
  let R := 3+2*(3*B/5)^2
  let T := 3-2*B/5
  have hr : 0 < R := by unfold R; positivity
  have ht : 0 ≤ T := by unfold T; linarith
  have u := mul_nonneg h0 (sub_nonneg.mpr h3)
  have v := mul_nonneg (sq_nonneg B) (sub_nonneg.mpr h3)
  have p1 : R*(1+a) ≤ T*(1+3*B/5) := by
    have H := mul_le_mul_of_nonneg_left ha hr.le
    unfold R T at *
    linarith only [H,h0,u,v,sq_nonneg B]
  have p2 : R*(2+a-b) ≤ T*(2+3*B/5-(3*B/5)^2) := by
    by_cases h : B ≤ 1/10
    · have H := mul_le_mul_of_nonneg_left (show a-b ≤ 21*B/100 by linarith) hr.le
      unfold R T at *
      linarith only [H,h0,mul_nonneg h0 (sub_nonneg.mpr h),
        mul_nonneg (sq_nonneg B) (sub_nonneg.mpr h),sq_nonneg B,mul_nonneg h0 (sq_nonneg B)]
    · have H := mul_le_mul_of_nonneg_left (show a-b ≤ 0 by linarith) hr.le
      unfold R T at *
      linarith only [H,h0,u,v,sq_nonneg B,mul_nonneg h0 (sq_nonneg B)]
  have p3 : R*(3+a-b-c) ≤ T*(3-(3*B/5)^2) := by
    have H := congrArg (fun r : ℝ => R*r) hB
    dsimp only [R,T] at H ⊢
    linarith only [H,h0,u,v,sq_nonneg B,mul_nonneg h0 (sq_nonneg B)]
  have p4 : R*(2+a-b-c+k) ≤ T*(2+6*B/5-2*(3*B/5)^2) := by
    have H := mul_le_mul_of_nonneg_left (show a-b-c+k ≤ 2*B/5 by linarith) hr.le
    unfold R T at *
    linarith only [H,h0,u,v,sq_nonneg B,mul_nonneg h0 (sq_nonneg B)]
  have H1 := mul_le_mul_of_nonneg_right p1 (sub_nonneg.mpr hx)
  have H2 := mul_le_mul_of_nonneg_right p2 (sub_nonneg.mpr hy)
  have H3 := mul_le_mul_of_nonneg_right p3 (sub_nonneg.mpr hz)
  have H4 := mul_le_mul_of_nonneg_right p4 hw
  have H5 := mul_le_mul_of_nonneg_left hs ht
  have H6 := mul_le_mul_of_nonneg_left (show a-b-c+k ≤ 2*B/5 by linarith) hr.le
  apply le_of_mul_le_mul_left _ hr
  unfold T R at *
  linarith only [H1,H2,H3,H4,H5,H6]

end OpenQuantumProblem15.Stability

#print axioms OpenQuantumProblem15.Stability.pair_root
#print axioms OpenQuantumProblem15.Stability.three_pairs
#print axioms OpenQuantumProblem15.Stability.cubic
#print axioms OpenQuantumProblem15.Stability.deficit
#print axioms OpenQuantumProblem15.Stability.phase_near
#print axioms OpenQuantumProblem15.Stability.trace_bound
#print axioms OpenQuantumProblem15.Stability.local_support

namespace OpenQuantumProblem15.Stability

theorem weighted_drop (E Z : ℝ)
    (hz : Z^2 ≤ 163461633/25000000*E)
    (hd : 0 ≤ -40548694177/77346000000-2450891/515640*E+Z) :
    False := by
  linarith only [hz,hd,sq_nonneg Z,sq_nonneg (Z-7/10)]

theorem pair_loss (m a b v w : ℝ)
    (hm : 0 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h : m^2=v+w) (h1 : v ≤ 4*a^2) (h2 : b^2=a^2+w) :
    (b-a)*m ≤ w := by
  have H : v ≤ 2*a*m := by
    by_contra! hV
    have HH : 0 ≤ 2*a*m := by positivity
    linarith only [mul_pos (sub_pos.mpr hV) (show 0 < v+2*a*m by linarith),
      mul_nonneg hv (sub_nonneg.mpr h1),
      mul_nonneg (sq_nonneg a) (show 0 ≤ m^2-v by linarith)]
  have hs : m ≤ a+b := by
    by_contra! hS
    linarith only [mul_pos (show 0 < (m-a)-b by linarith)
      (show 0 < (m-a)+b by linarith),h,h2,H]
  have hs' : a ≤ b := by
    by_contra! hS
    linarith only [mul_pos (sub_pos.mpr hS) (show 0 < a+b by linarith),hw,h2]
  linarith only [mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr hs),h2]

theorem unit_loss (m n a b c d e f v w : ℝ) (hm : 0 < m)
    (hn : m^2+n^2=1) (h : m^2=v+w)
    (h1 : (b-a)*m ≤ w) (h2 : (d-c)*m ≤ v) (h3 : f-e ≤ n) :
    (b-a)+(d-c)+(f-e) ≤ 1414214/1000000 := by
  have H : b-a+(d-c) ≤ m := by
    apply le_of_mul_le_mul_right _ hm
    linarith only [h1,h2,h]
  linarith only [H,h3,hn,sq_nonneg (m-707107/1000000),sq_nonneg (n-707107/1000000)]

end OpenQuantumProblem15.Stability

#print axioms OpenQuantumProblem15.Stability.weighted_drop
#print axioms OpenQuantumProblem15.Stability.pair_loss
#print axioms OpenQuantumProblem15.Stability.unit_loss


namespace OpenQuantumProblem15.Stability

theorem middle_support (a b c d x y z w : ℝ)
    (ha : a ≤ 19/10) (hb : b ≤ 19/10) (hc : c ≤ 19/10)
    (hs : a+b+c+d ≤ 619/100)
    (hcut : a+b+c ≤ 557/100 ∨ a+b+c+d ≤ 61/10)
    (hx : y ≤ x) (hy : z ≤ y) (hz : w ≤ z) (hw : 0 ≤ w)
    (ht : 256*x+144*y+144*z-81*w ≤ 593)
    (hu : 100*x+70*y+70*z-49*w ≤ 249) :
    a*(1+x)+b*(1+y)+c*(1+z)+d*(1+w) ≤ 9+x+y+z+w := by
  have H1 := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hx)
  have H2 := mul_le_mul_of_nonneg_right (show a+b ≤ 19/5 by linarith) (sub_nonneg.mpr hy)
  rcases hcut with h|h
  · have H3 := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hz)
    have H4 := mul_le_mul_of_nonneg_right hs hw
    linarith only [H1,H2,H3,H4,hs,ht,hx,hy,hz,hw]
  · have H3 := mul_le_mul_of_nonneg_right (show a+b+c ≤ 57/10 by linarith) (sub_nonneg.mpr hz)
    have H4 := mul_le_mul_of_nonneg_right h hw
    linarith only [H1,H2,H3,H4,h,hu,hx,hy,hz,hw]

end OpenQuantumProblem15.Stability

#print axioms OpenQuantumProblem15.Stability.middle_support
