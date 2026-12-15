module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanJoint

@[expose] public section

namespace OpenQuantumProblem15

namespace Fan
open OrbitSOS

theorem cost_joint {C w z r k D t u L loZ hiZ E F : ℝ}
    (hc : 1/2 ≤ C) (hk : k ≤ 1) (hk' : 0 ≤ k)
    (hu : w ≤ u) (hz : z*w ≤ L) (hlo : loZ ≤ z*r) (hhi : z*r ≤ hiZ)
    (hr : 0 ≤ z*r) (he : C*(1/2-t)+2*(z*r) ≤ E) (hf : z*D ≤ F) :
    C+w/2-t-2*C*L + min ((2*t-u)*loZ) ((2*t-u)*hiZ) + (L-E)*k-2*F ≤
      joint C w z r k D t := by
  have hh : min ((2*t-u)*loZ) ((2*t-u)*hiZ) ≤ (2*t-u)*(z*r) := by
    rcases le_total 0 (2*t-u) with h|h
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hlo h)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hhi h)
  unfold joint
  linarith only [hh,mul_le_mul_of_nonneg_right he hk',
    mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ 2*C-k by linarith),
    mul_le_mul_of_nonneg_right hu hr,hf]

theorem positive_dn {x y : ℕ} (h : 0 < dn x y) : 0 < x ∧ 0 < y := by
  constructor
  · by_contra! e
    simp [Nat.eq_zero_of_le_zero e,dn] at h
    exact (by decide : ¬0 < Nat.div 0 100000000) h
  · by_contra! e
    simp [Nat.eq_zero_of_le_zero e,dn] at h
    exact (by decide : ¬0 < Nat.div 0 100000000) h

theorem unclip {P N A B : ℕ} {x y d : ℝ}
    (h : 0 < dn A (lo (P-N) B))
    (hA : val A ≤ x) (hB : d ≤ val B) (hd : 0 < d)
    (hE : val P-val N ≤ y) :
    val (dn A (lo (P-N) B)) ≤ x*(y/d) := by
  have hl := (positive_dn h).2
  have hp : N ≤ P := by
    by_contra! he
    rw [Nat.sub_eq_zero_of_le he.le] at hl
    change 0 < 0*100000000/B at hl
    simp at hl
  have hb : 0 < B := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,show val 0=0 by norm_num [val]] at hB
    exact (not_lt.mpr hB) hd
  refine val_lower_mul hA ((val_lo _ _ hb).trans ?_)
  rw [← val_sub hp] at hE
  exact div_le_div₀ ((val_nonneg _).trans hE) hE hd hB


theorem signed_min (i j l u : ℕ) (h : val l ≤ val u) :
    val (dn (i-j) l)-val (up (j-i) u) ≤
      min ((val i-val j)*val l) ((val i-val j)*val u) :=
  le_min (lowerTerm i j l u _ le_rfl h) (lowerTerm i j l u _ h le_rfl)

end Fan
end OpenQuantumProblem15
