module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanLoss

@[expose] public section

namespace OpenQuantumProblem15

namespace Fan

theorem val_unit : val s=1 := by norm_num [val,s]
theorem val_half_unit : val h=1/2 := by norm_num [val,h]

theorem loss_bound {a b m A B q Q x y : ℕ} {C z R β θ v u : ℝ}
    (hc : val c ≤ C) (hC : 0 < C) (hz : 0 ≤ z)
    (hq : z ≤ val q) (hQ : val Q ≤ z) (hR : 0 < R)
    (ha : 0 < A) (hA : val A ≤ R) (hB : R ≤ val B)
    (hβ : val b ≤ β) (hθ : 0 ≤ θ) (hv : 0 ≤ v) (hn : 0 ≤ z-C*θ)
    (hu : u+β*v ≤ val m)
    (hr : C*(1+θ) ≤ z-v+(z-C*θ)*u/R)
    (h : let k := q+up q (hi m A)-c
         let d := dn c (s+lo m A)
         let f := dn d (sqLo (x+y))
         (Nat.beq k 0 || (Nat.ble 1 f &&
           Nat.ble (x*x) (s*(s+lo (dn b Q) B)) &&
           Nat.ble (y*y) (s*(s+lo (dn b c) (B+m))) &&
           Nat.ble (hi (sq k) f) a)) = true) :
    v*θ ≤ val a := by
  obtain ⟨hl,hh,hd,ht,he⟩ :=
    OrbitSOS.loss_line hC hR (val_nonneg m) ((val_nonneg b).trans hβ) hv hθ hn hu hr
  have hm := val_nonneg m
  have hpa := val_pos ha
  have hm' := val_hi m A ha
  have hma := div_le_div_of_nonneg_left hm (val_pos ha) hA
  have hlo : val (lo m A) ≤ val m/val A := val_lo _ _ ha
  have hp := val_nonneg (lo m A)
  have hk : z+z*(val m/val A)-C ≤ val (q+up q (hi m A)-c) := by
    refine le_trans ?_ (val_sub_cut _ _)
    rw [val_add]
    exact sub_le_sub (add_le_add hq ((mul_le_mul hq hm' (by positivity)
      (val_nonneg _)).trans (val_up _ _))) hc
  have hk' : z+z*(val m/R)-C ≤ z+z*(val m/val A)-C := by
    linarith only [mul_le_mul_of_nonneg_left hma hz]
  refine evaluate_loss (L':=C*(1+val m/val A)) h (hk'.trans hk) ?_ ?_ ?_ ?_ ?_ (mul_nonneg hv hθ) hl hθ hh hd he
  · rw [← val_add]
    refine (val_dn _ _).trans (mul_le_mul ?_ (val_sqLo _) (val_nonneg _) (by positivity))
    refine (val_dn _ _).trans ?_
    rw [val_add,val_unit]
    exact mul_le_mul hc (add_le_add le_rfl hlo) (by positivity) hC.le
  · positivity
  · apply le_trans _ (mul_le_mul_of_nonneg_right hk hl.le)
    linarith only [mul_le_mul_of_nonneg_left hma (sq_nonneg C)]
  · exact add_le_add le_rfl (lower_fraction hR hB hβ hQ)
  · rw [ht]
    exact add_le_add le_rfl (lower_fraction (add_pos_of_pos_of_nonneg hR hm)
      (by rw [val_add]; exact add_le_add hB le_rfl) hβ hc)

end Fan

end OpenQuantumProblem15
