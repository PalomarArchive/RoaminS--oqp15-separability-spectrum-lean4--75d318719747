module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.OrbitLoss
public import OQP15.FanRelax

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Fan

theorem square_lower {x z : ℕ} (h : x*x ≤ s*(s+z)) : (val x)^2 ≤ 1+val z := by
  have hh : (x:ℝ)*x ≤ (s:ℝ)*(s+z) := by exact_mod_cast h
  unfold s at hh
  norm_num at hh
  unfold val
  linarith

theorem val_sqLo (x : ℕ) : val (sqLo x) ≤ (val x)^2 := by
  rw [pow_two]
  exact val_dn x x

theorem evaluate_loss {a k f x y z z' : ℕ} {K L L' N J θ e : ℝ}
    (h : (Nat.beq k 0 || (Nat.ble 1 f &&
      Nat.ble (x*x) (s*(s+z)) && Nat.ble (y*y) (s*(s+z')) &&
      Nat.ble (hi (sq k) f) a)) = true)
    (hk : K ≤ val k) (hf : val f ≤ L'*(val x+val y)^2)
    (hl' : 0 ≤ L') (hcross : K*L' ≤ val k*L)
    (hn : 1+val z ≤ N) (ht : 1+val z' ≤ N-J*K/L)
    (he : 0 ≤ e) (hL : 0 < L) (hx : 0 ≤ θ) (hK : L*θ ≤ K)
    (hd : 0 < N-J*θ) (hr : e*(N-J*θ) ≤ θ*(K-L*θ)) : e ≤ val a := by
  simp only [Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
  have h₀ : 0 ≤ K := (mul_nonneg hL.le hx).trans hK
  rcases h with h|⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩
  · rw [h,show val 0=0 by norm_num [val]] at hk
    have hu : K-L*θ ≤ 0 := by linarith only [hk,mul_nonneg hL.le hx]
    exact (nonpos_of_mul_nonpos_left (hr.trans (mul_nonpos_of_nonneg_of_nonpos hx hu)) hd).trans
      (val_nonneg _)
  · have hh := OrbitSOS.affine_enclosure hL hx hK ((square_lower h₂).trans hn)
      ((square_lower h₃).trans ht) hd hr
    refine le_trans ?_ ((val_hi (sq k) f h₁).trans (val_mono h₄))
    apply (le_div_iff₀ (val_pos h₁)).mpr
    refine le_trans ?_ (val_up k k)
    apply le_of_mul_le_mul_right _ hL
    linarith only [mul_le_mul_of_nonneg_right hh hl',
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf he) hL.le,
      mul_le_mul_of_nonneg_left hcross h₀,
      mul_le_mul_of_nonneg_right hk (mul_nonneg (val_nonneg k) hL.le)]

theorem lower_fraction {i j D : ℕ} {u v d : ℝ}
    (hd : 0 < d) (hD : d ≤ val D)
    (hi : val i ≤ u) (hj : val j ≤ v) :
    val (lo (dn i j) D) ≤ u*v/d := by
  have hp : 0 < D := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,show val 0=0 by norm_num [val]] at hD
    exact (not_lt.mpr hD) hd
  have h₀ := mul_nonneg ((val_nonneg _).trans hi) ((val_nonneg _).trans hj)
  refine (val_lo _ _ hp).trans (div_le_div₀ h₀ ?_ hd hD)
  exact (val_dn _ _).trans (mul_le_mul hi hj (val_nonneg _) ((val_nonneg _).trans hi))

end Fan
end OpenQuantumProblem15
