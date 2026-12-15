module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanBlocked

@[expose] public section

namespace OpenQuantumProblem15

namespace Fan

theorem upper_quotient {a b : ℕ} {u v : ℝ} (hb : 0 < b)
    (hu : u ≤ val a) (hv : val b ≤ v) : u/v ≤ val (hi a b) :=
  (div_le_div₀ (val_nonneg _) hu (val_pos hb) hv).trans (val_hi _ _ hb)

theorem low_ratio {x y z a : ℝ}
    (hk : z ≤ y) (ha : (1-x)/2 ≤ a)
    (hd : y-z < 2*a) :
    (1-x-y+z)*a/(2*a-(y-z)) ≤ (1-x)/2 := by
  apply (div_le_iff₀ (sub_pos.mpr hd)).mpr
  linarith only [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr ha)]

theorem val_diff_positive {a b : ℕ} (h : b < a) : 0 < a-b ∧ val (a-b)=val a-val b :=
  ⟨Nat.sub_pos_of_lt h,val_sub h.le⟩

theorem weight_ratio {l u v w r R j : ℕ} {X Y Z : ℝ}
    (b : Physical X Y Z l u v w r R)
    (hg : ceilHalf (s-l) ≤ j) (hk : w-r < 2*j) :
    let G := (1-X-Y+Z)*val j/(2*val j-(Y-Z))
    Y-Z < 2*val j ∧ 0 ≤ G ∧
      G ≤ val (small (ceilHalf (s-l)) (hi (up (s+R-l-v) j) (2*j-(w-r)))) := by
  have hh : Y-Z ≤ val (w-r) := by linarith only [val_sub_cut w r,b.hw,b.hr]
  have ha := b.mass.trans (val_mono hg)
  have he : Y-Z < 2*val j := by rw [← val_double]; exact hh.trans_lt (val_lt hk)
  refine ⟨he,div_nonneg (mul_nonneg b.hf (val_nonneg _)) (sub_pos.mpr he).le,?_⟩
  rw [val_small]
  refine le_min ((low_ratio b.hk ha he).trans b.mass) ?_
  apply upper_quotient (Nat.sub_pos_of_lt hk)
  · apply val_upper_mul _ le_rfl (val_nonneg _)
    have hl := val_sub_cut (s+R) l
    rw [val_add,val_unit] at hl
    linarith only [hl,val_sub_cut (s+R-l) v,b.hl,b.hv,b.hR]
  · rw [val_sub hk.le,val_double]
    exact sub_le_sub_left hh _

theorem fraction_change {X Z ξ z u C a A : ℝ}
    (hξ : 0 ≤ ξ) (hu : ξ ≤ z) (hx : X ≤ u) (hd : Z ≤ X) (hr : 0 ≤ Z)
    (ha : a < C) (hA : A ≤ C*(C-a)) (h : z*Z < A) :
    ξ*Z < C*(C-a) ∧ 0 ≤ ξ*(X-Z)*(C-a)/(C*(C-a)-ξ*Z) ∧
    ξ*(X-Z)*(C-a)/(C*(C-a)-ξ*Z) ≤ z*(u-Z)*(C-a)/(A-z*Z) := by
  have hp := sub_pos.mpr ha
  have hz := hξ.trans hu
  have hn := mul_le_mul_of_nonneg_right hu hr
  have he := (hn.trans_lt h).trans_le hA
  refine ⟨he,div_nonneg (mul_nonneg (mul_nonneg hξ (sub_nonneg.mpr hd)) hp.le)
    (sub_pos.mpr he).le,?_⟩
  exact div_le_div₀ (mul_nonneg (mul_nonneg hz (sub_nonneg.mpr (hd.trans hx))) hp.le)
    (mul_le_mul_of_nonneg_right (mul_le_mul hu (sub_le_sub_right hx Z) (sub_nonneg.mpr hd) hz) hp.le)
    (sub_pos.mpr h) (sub_le_sub hA hn)

theorem fraction_endpoint {Z z u C a A t : ℝ}
    (hz : 0 ≤ z) (ha : a < C) (h : z*Z < A) (ht : z*t < A)
    (he : (z*u-A)*(t-Z) ≥ 0) :
    z*(u-Z)*(C-a)/(A-z*Z) ≤ z*(u-t)*(C-a)/(A-z*t) := by
  apply (div_le_div_iff₀ (sub_pos.mpr h) (sub_pos.mpr ht)).mpr
  linarith only [mul_nonneg (mul_nonneg hz (sub_pos.mpr ha).le) he]

end Fan
end OpenQuantumProblem15
