module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanGeometry

@[expose] public section

namespace OpenQuantumProblem15

namespace Fan

theorem endpoint_low {l u : ℕ} {x : ℝ} (hl : val l ≤ x) (hu : x ≤ val u)
    (hu' : u ≤ s) :
    val (small (dn l (s-l)) (dn u (s-u))) ≤ x*(1-x) := by
  have hl' : l ≤ s := le_trans (show l ≤ u by
    have hh := hl.trans hu
    unfold val at hh
    have he : (l:ℝ) ≤ u := by linarith
    exact_mod_cast he) hu'
  rw [val_small]
  have h₁ := val_dn l (s-l)
  have h₂ := val_dn u (s-u)
  rw [val_sub hl',val_unit] at h₁
  rw [val_sub hu',val_unit] at h₂
  rcases le_total (val l+x) 1 with h|h
  · exact (min_le_left _ _).trans (by
      linarith only [h₁,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr h)])
  · exact (min_le_right _ _).trans (by
      linarith only [h₂,mul_nonneg (sub_nonneg.mpr hu)
        (show 0 ≤ val u+x-1 by linarith)])

theorem ridge_d {l u v r R : ℕ} {x y z : ℝ}
    (hl : val l ≤ x) (hu : x ≤ val u) (hv : val v ≤ y)
    (hr : val r ≤ z) (hR : z ≤ val R) (hd : z ≤ x) :
    (x-z)*(1-x-y+z) ≤ val (parabola (ceilHalf (s-v)) (l-R) (u-r)) := by
  refine parabola_upper (val_chop (sub_nonneg.mpr hd) (by linarith))
    (le_trans (by linarith) (val_sub_cut u r)) (sub_nonneg.mpr hd) ?_
  linarith only [val_sub_cut s v,val_unit,hv,val_ceilHalf (s-v)]

theorem ridge_r {w r R : ℕ} {y z : ℝ}
    (hw : y ≤ val w) (hr : val r ≤ z) (hR : z ≤ val R) :
    z*(y-z) ≤ val (parabola (ceilHalf w) r R) :=
  parabola_upper hr hR ((val_nonneg _).trans hr) (by linarith [val_ceilHalf w])

theorem val_upper_mul {a b : ℕ} {x y : ℝ} (hx : x ≤ val a) (hy : y ≤ val b) (hy' : 0 ≤ y) :
    x*y ≤ val (up a b) :=
  (mul_le_mul hx hy hy' (val_nonneg _)).trans (val_up _ _)

theorem val_lower_mul {a b : ℕ} {x y : ℝ} (hx : val a ≤ x) (hy : val b ≤ y) :
    val (dn a b) ≤ x*y :=
  (val_dn _ _).trans (mul_le_mul hx hy (val_nonneg _) ((val_nonneg _).trans hx))

end Fan
end OpenQuantumProblem15
