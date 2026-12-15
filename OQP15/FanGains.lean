module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanRange

@[expose] public section

namespace OpenQuantumProblem15

namespace Fan

variable {l u v w r R a n : ℕ} {X Y Z : ℝ}

theorem lo_real {a b : ℕ} {x y : ℝ} (ha : val a ≤ x) (hb : y ≤ val b) (hy : 0 < y) :
    val (lo a b) ≤ x/y := by
  have hp : 0 < b := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,show val 0=0 by norm_num [val]] at hb
    exact (not_lt.mpr hb) hy
  exact (val_lo _ _ hp).trans (div_le_div₀ ((val_nonneg _).trans ha) ha hy hb)

theorem Bounds.gains (b : Bounds l u v w r R a n X Y Z) :
    let z := 1-X+val a-val n
    let G := Z*((z+val n)*(1/2-z*X)/(1/2-z*Z))
    val (gainL l u r a n) ≤ G ∧ G ≤ val (gainH l u R a n) := by
  obtain ⟨hz,hl,hu,hm,hx⟩ := b.bounds
  obtain ⟨_,hb,hB,hX⟩ := b.beta
  constructor
  · apply val_lower_mul b.hr
    apply lo_real _ hb hB
    rw [← val_half_unit]
    exact val_lower_mul (by rw [val_add]; exact add_le_add hl le_rfl)
      (by rw [val_sub b.hw'.le]; exact sub_le_sub_left hx _)
  · have hn := val_nonneg n
    apply val_upper_mul b.hR
    · apply upper_quotient b.hb _ b.beta.1
      refine val_upper_mul (by rw [val_add]; exact add_le_add hu le_rfl) ?_ (sub_nonneg.mpr hX.le)
      rw [← val_half_unit,mul_comm (1-X+val a-val n) X]
      exact (sub_le_sub_left hm _).trans (val_sub_cut _ _)
    · exact div_nonneg (mul_nonneg (add_nonneg hz.le hn) (sub_nonneg.mpr hX.le)) hB.le

theorem Bounds.base (b : Bounds l u v w r R a n X Y Z)
    (h : up a u ≤ sqLo (gap l u)+gainL l u r a n) :
    val (baseL l u r a n) ≤ (1/2-X)^2-val a*X+val (gainL l u r a n) := by
  rw [baseL,val_sub h,val_add]
  have hh := distance (m:=Fan.h) b.hl b.hu
  rw [val_half_unit] at hh
  unfold gap
  linarith only [hh,val_upper_mul (le_refl (val a)) b.hu (b.z.trans b.hd)]

end Fan
end OpenQuantumProblem15
