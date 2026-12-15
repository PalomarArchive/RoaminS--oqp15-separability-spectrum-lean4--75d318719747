module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.Fan.Common
public import OQP15.OrbitSOS

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Fan

noncomputable def val (a : ℕ) : ℝ := a / 100000000

theorem val_nonneg (a) : 0 ≤ val a := by unfold val; positivity

theorem val_pos {a} (h : 0 < a) : 0 < val a := by unfold val; positivity

theorem val_mono {a b} (h : a ≤ b) : val a ≤ val b := by
  unfold val
  gcongr

theorem val_lt {a b} (h : a < b) : val a < val b := by
  unfold val
  gcongr

theorem val_add (a b) : val (a+b) = val a+val b := by simp [val,add_div]

theorem val_sub {a b} (h : b ≤ a) : val (a-b) = val a-val b := by
  simp [val,Nat.cast_sub h,sub_div]

theorem val_dn (a b) : val (dn a b) ≤ val a*val b := by
  have hh : dn a b * 100000000 ≤ a*b := Nat.div_mul_le_self _ _
  have h : (dn a b:ℝ)*100000000 ≤ (a:ℝ)*b := by exact_mod_cast hh
  unfold val
  linarith

theorem ceil_mul (a b : ℕ) (hb : 0 < b) : a ≤ ((a+(b-1))/b)*b := by
  have h := Nat.mod_add_div (a+(b-1)) b
  have hl := Nat.mod_lt (a+(b-1)) hb
  rw [Nat.mul_comm]
  omega

theorem val_up (a b) : val a*val b ≤ val (up a b) := by
  have hh : a*b ≤ up a b * 100000000 := ceil_mul (a*b) 100000000 (by decide)
  have h : (a:ℝ)*b ≤ (up a b:ℝ)*100000000 := by exact_mod_cast hh
  unfold val
  linarith

theorem val_hi (a b) (hb : 0 < b) : val a/val b ≤ val (hi a b) := by
  have hh : a*100000000 ≤ hi a b * b := ceil_mul _ _ hb
  have h : (a:ℝ)*100000000 ≤ (hi a b:ℝ)*b := by exact_mod_cast hh
  apply (div_le_iff₀ (val_pos hb)).mpr
  unfold val
  linarith

theorem val_lo (a b) (hb : 0 < b) : val (lo a b) ≤ val a/val b := by
  have hh : lo a b*b ≤ a*100000000 := Nat.div_mul_le_self _ _
  have h : (lo a b:ℝ)*b ≤ (a:ℝ)*100000000 := by exact_mod_cast hh
  apply (le_div_iff₀ (val_pos hb)).mpr
  unfold val
  linarith

theorem budget (u j A Y : ℕ) (ha : 0 < A) (hy : 0 < Y)
    (hm : 0 < s-hi u A-hi j Y) :
    val u/val A+val j/val Y+val (s-hi u A-hi j Y) ≤ 1 := by
  rw [val_sub (show hi j Y ≤ s-hi u A by omega),val_sub (show hi u A ≤ s by omega)]
  have he : val s=1 := by norm_num [val,s]
  linarith only [he,val_hi u A ha,val_hi j Y hy]

theorem lowerTerm (R A t T : ℕ) (x : ℝ) (hl : val t ≤ x) (hu : x ≤ val T) :
    val (dn (R-A) t)-val (up (A-R) T) ≤ (val R-val A)*x := by
  rcases le_total R A with h|h
  · have hh := val_up (A-R) T
    have hz : val (dn (R-A) t)=0 := by simp [Nat.sub_eq_zero_of_le h,dn,val]
    rw [val_sub h] at hh
    linarith only [hz,hh,mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr (val_mono h))]
  · have hh := val_dn (R-A) t
    have hz : val (up (A-R) T)=0 := by norm_num [Nat.sub_eq_zero_of_le h,up,val]
    rw [val_sub h] at hh
    linarith only [hz,hh,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr (val_mono h))]

end Fan
end OpenQuantumProblem15
