module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanLossBound

@[expose] public section

namespace OpenQuantumProblem15

namespace Fan

theorem val_big (i j : ℕ) : val (big i j) = max (val i) (val j) := by
  unfold big
  by_cases h : i ≤ j
  · rw [Nat.ble_eq.mpr h,Bool.cond_true,max_eq_right (val_mono h)]
  · rw [Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp h),Bool.cond_false,max_eq_left (val_mono (le_of_not_ge h))]

theorem val_small (i j : ℕ) : val (small i j) = min (val i) (val j) := by
  unfold small
  by_cases h : i ≤ j
  · rw [Nat.ble_eq.mpr h,Bool.cond_true,min_eq_left (val_mono h)]
  · rw [Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp h),Bool.cond_false,min_eq_right (val_mono (le_of_not_ge h))]

theorem val_chop {i j : ℕ} {x : ℝ} (hx : 0 ≤ x) (hi : val i-val j ≤ x) : val (i-j) ≤ x := by
  rcases le_total j i with h|h
  · rwa [val_sub h]
  · rwa [Nat.sub_eq_zero_of_le h,show val 0=0 by norm_num [val]]

theorem val_ceilHalf (i : ℕ) : val i ≤ 2*val (ceilHalf i) := by
  have h : i ≤ ceilHalf i*2 := ceil_mul i 2 (by decide)
  have he : (i:ℝ) ≤ (ceilHalf i:ℝ)*2 := by exact_mod_cast h
  unfold val
  linarith

theorem distance {l u m : ℕ} {x : ℝ} (hl : val l ≤ x) (hu : x ≤ val u) :
    val (sqLo (big (m-u) (l-m))) ≤ (val m-x)^2 := by
  have hd : val (big (m-u) (l-m)) ≤ |val m-x| := by
    rw [val_big]
    exact max_le (val_chop (abs_nonneg _) ((sub_le_sub_left hu _).trans (le_abs_self _)))
      (val_chop (abs_nonneg _) ((sub_le_sub_right hl _).trans
        (by rw [abs_sub_comm]; exact le_abs_self _)))
  exact (val_sqLo _).trans ((pow_le_pow_left₀ (val_nonneg _) hd 2).trans_eq (sq_abs _))

theorem near_upper {l u : ℕ} {x : ℝ} (hl : val l ≤ x) (hu : x ≤ val u) :
    x*(1-x) ≤ val (near l u) := by
  apply le_trans _ (val_sub_cut _ _)
  have he := distance (m:=h) hl hu
  rw [val_half_unit] at he
  rw [show val 25000000=1/4 by norm_num [val]]
  unfold gap
  linarith

theorem parabola_upper {l u m : ℕ} {x y : ℝ} (hl : val l ≤ x) (hu : x ≤ val u)
    (hx : 0 ≤ x) (he : x+y ≤ 2*val m) : x*y ≤ val (parabola m l u) := by
  apply le_trans _ (val_sub_cut _ _)
  have hh : val m^2 ≤ val (sq m) := by rw [pow_two]; exact val_up m m
  linarith only [distance hl hu (m:=m),hh,mul_le_mul_of_nonneg_left he hx]

end Fan
end OpenQuantumProblem15
