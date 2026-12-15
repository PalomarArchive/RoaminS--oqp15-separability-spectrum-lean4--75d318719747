module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanFixed

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Fan

theorem excluded {a b e D : ℕ} {τ : ℝ} (ht : τ ≤ 1/2)
    (he : e+ceilHalf b < D ∨ e < D ∧ b*b < 4*a*(D-e))
    (hf : (D:ℝ)+(a:ℝ)*τ^2 ≤ e+b*τ) : False := by
  rcases he with h|⟨h,h'⟩
  · have hb : b ≤ 2*ceilHalf b := by rw [Nat.mul_comm]; exact ceil_mul b 2 (by decide)
    have hu : 2*e+b < 2*D := by omega
    have hx : 2*(e:ℝ)+b < 2*D := by exact_mod_cast hu
    linarith only [hx,hf,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) b),
      show 0 ≤ (a:ℝ)*τ^2 by positivity]
  · have hd : (b:ℝ)*b < 4*a*((D-e:ℕ):ℝ) := by exact_mod_cast h'
    rw [Nat.cast_sub h.le] at hd
    linarith only [hd,mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α:=ℝ) a),
      sq_nonneg (2*(a:ℝ)*τ-b)]

theorem cap_valid {a b e t D S : ℕ} {τ : ℝ}
    (h1 : b*S < 2*a*t) (h2 : e*S*S+b*t*S ≤ D*S*S+a*t*t)
    (hf : (D:ℝ)+(a:ℝ)*τ^2 ≤ e+b*τ) :
    τ*S ≤ t := by
  have hh : (b:ℝ)*S < 2*a*t := by exact_mod_cast h1
  have he : (e:ℝ)*S*S+b*t*S ≤ (D:ℝ)*S*S+(a:ℝ)*t*t := by exact_mod_cast h2
  by_contra! h
  linarith only [mul_le_mul_of_nonneg_right hf (sq_nonneg (S:ℝ)),he,
    mul_pos (sub_pos.mpr hh) (sub_pos.mpr h),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) (sq_nonneg (τ*S-t))]

theorem bound_helper {a b e cap D : ℕ} {τ : ℝ} (ht : τ ≤ 1/2)
    (hb : (bif Nat.beq cap 0 then
    (Nat.blt (e+ceilHalf b) D ||
      (Nat.blt e D && Nat.blt (b*b) (4*a*(D-e))))
    else
      Nat.blt (b*s) (2*a*(cap-1)) &&
      Nat.ble (e*s*s+b*(cap-1)*s) (D*s*s+a*(cap-1)*(cap-1))) = true)
    (hf : (D:ℝ)+a*τ^2 ≤ e+b*τ) :
    cap ≠ 0 ∧ τ ≤ val (cap-1) := by
  by_cases hc : cap=0
  · subst cap
    rw [show Nat.beq 0 0 = true by rfl,Bool.cond_true] at hb
    simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.blt_eq] at hb
    exact (excluded ht hb hf).elim
  · have hn : Nat.beq cap 0 = false := Bool.eq_false_iff.mpr (fun h => hc (by simpa only [Nat.beq_eq] using h))
    rw [hn,Bool.cond_false] at hb
    simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at hb
    refine ⟨hc,(le_div_iff₀ (by norm_num : (0:ℝ)<100000000)).mpr ?_⟩
    simpa only [s,Nat.cast_ofNat] using cap_valid hb.1 hb.2 hf

theorem real_bound {g j cap : ℕ} {τ : ℝ} (ht : τ ≤ 1/2)
    (hb : bound g j cap = true)
    (hf : ((25000000:ℕ):ℝ)+((s-2*g:ℕ):ℝ)*τ^2 ≤
      ((up p j + up g (p-h-j/2):ℕ):ℝ)+(up g j:ℝ)*τ) :
    cap ≠ 0 ∧ τ ≤ val (cap-1) :=
  by
  have hh := hb
  rw [bound] at hh
  simp only [Bool.and_eq_true] at hh
  exact bound_helper (D:=25000000) (a:=s-2*g) (b:=up g j) (e:=up p j+up g (p-h-j/2))
    ht hh.2 hf

end Fan
end OpenQuantumProblem15
