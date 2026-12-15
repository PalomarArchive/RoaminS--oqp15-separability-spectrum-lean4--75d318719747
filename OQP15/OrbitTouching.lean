module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.LocalStrict

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitSOS

theorem touching (a b v t x G K R D A U τ w W r μ μ' ξ : ℝ)
    (hs : a^2+b^2+K < R) (hk : 0 ≤ K) (hg : 0 ≤ G)
    (hv : v^2 ≤ K*G) (hD : (1/2-w)^2 ≤ D)
    (hA : t^2+x^2+G+D ≤ A) (hr : 0 ≤ r) (hr' : 0 < r → 0 < G)
    (hW : 0 < W) (hm : 0 ≤ μ) (hm' : 0 ≤ μ') (ho : W*μ' ≤ w*μ)
    (hz : ξ ≤ 1-w-μ) (hid : r=0 → 1/4-ξ*w+t^2 ≤ A)
    (hU : R ≤ U) (hτ : τ^2 ≤ (a*t+b*x+v)^2) (he : A*U ≤ τ^2) :
    w=1/2 ∧ μ=0 ∧ μ'=0 ∧ t=0 ∧ r=0 := by
  have hp : 0 < R := by nlinarith [sq_nonneg a,sq_nonneg b]
  have hD' := (sq_nonneg _).trans hD
  have hA' : 0 ≤ A := by linarith [sq_nonneg t,sq_nonneg x]
  have hu := mul_le_mul_of_nonneg_left hU hA'
  obtain ⟨ht,hx,hg'⟩ := special a b v t x G K R hs hk hg hv
    (by linarith only [mul_le_mul_of_nonneg_left hA hp.le,mul_nonneg hp.le hD',hu,he,hτ])
  have hr0 : r=0 := hr.eq_or_lt.elim Eq.symm fun h => ((hr' h).ne hg'.symm).elim
  have hv0 : v=0 := by rw [hg',mul_zero] at hv; nlinarith
  rw [ht,hx,hv0] at hτ
  have hA0 : A=0 := by
    by_contra hn
    have hu' := mul_pos (lt_of_le_of_ne hA' (Ne.symm hn)) (hp.trans_le hU)
    linarith
  have hw : w=1/2 := by rw [ht,hx,hg',hA0] at hA; nlinarith
  have hm0 : μ=0 := by
    have h := hid hr0
    rw [ht,hw,hA0] at h
    linarith
  rw [hm0,mul_zero] at ho
  exact ⟨hw,hm0,le_antisymm (nonpos_of_mul_nonpos_right ho hW) hm',ht,hr0⟩

theorem exchange (w W μ μ' r t : ℝ)
    (h₁ : W*μ' ≤ w*μ → w=1/2 ∧ μ=0 ∧ μ'=0 ∧ t=0 ∧ r=0)
    (h₂ : w*μ ≤ W*μ' → W=1/2 ∧ μ'=0 ∧ μ=0 ∧ t=0 ∧ r=0) :
    w=1/2 ∧ W=1/2 ∧ μ=0 ∧ μ'=0 ∧ t=0 ∧ r=0 := by
  rcases le_total (W*μ') (w*μ) with h|h
  · obtain ⟨hw,hm,hm',ht,hr⟩ := h₁ h
    exact ⟨hw,(h₂ (by rw [hm,hm',mul_zero,mul_zero])).1,hm,hm',ht,hr⟩
  · obtain ⟨hw,hm',hm,ht,hr⟩ := h₂ h
    exact ⟨(h₁ (by rw [hm,hm',mul_zero,mul_zero])).1,hw,hm,hm',ht,hr⟩

end OrbitSOS
end OpenQuantumProblem15
