module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.OrbitSOS

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitSOS

theorem special (a b v t x G K R : ℝ)
    (hs : a^2+b^2+K < R) (hk : 0 ≤ K) (hg : 0 ≤ G)
    (hv : v^2 ≤ K*G)
    (he : R*(t^2+x^2+G) ≤ (a*t+b*x+v)^2) :
    t = 0 ∧ x = 0 ∧ G = 0 := by
  let z := a*t+b*x
  have hc : z^2 ≤ (a^2+b^2)*(t^2+x^2) := by
    unfold z
    linarith only [sq_nonneg (a*x-b*t)]
  have he' : (z+v)^2 ≤ (a^2+b^2+K)*(t^2+x^2+G) := by
    have hj : 2*z*v ≤ (a^2+b^2)*G + K*(t^2+x^2) := by
      have h := mul_le_mul hc hv (sq_nonneg v) (by positivity)
      have hd : (2*z*v)^2 ≤ ((a^2+b^2)*G+K*(t^2+x^2))^2 := by
        linarith only [h,sq_nonneg ((a^2+b^2)*G-K*(t^2+x^2))]
      exact le_of_sq_le_sq hd (by positivity)
    linarith only [hc,hv,hj]
  have hn : t^2+x^2+G ≤ 0 := by
    by_contra! h
    exact (mul_lt_mul_of_pos_right hs h).not_ge (he.trans he')
  exact ⟨by nlinarith [sq_nonneg x],by nlinarith [sq_nonneg t],
    by nlinarith [sq_nonneg x,sq_nonneg t]⟩

theorem special_guard (a b v t x G K R : ℝ)
    (hs : a^2+b^2+K < R) (hk : 0 ≤ K) (hg : 0 ≤ G)
    (hv : v^2 ≤ K*G) (hne : t ≠ 0 ∨ x ≠ 0 ∨ G ≠ 0) :
    (a*t+b*x+v)^2 < R*(t^2+x^2+G) := by
  by_contra! he
  obtain ⟨rfl,rfl,rfl⟩ := special a b v t x G K R hs hk hg hv he
  simp at hne

end OrbitSOS
end OpenQuantumProblem15
