module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.OrbitSOS

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitSOS

theorem small_sos (a b v t x G k f : ℝ)
    (hu : a^2 ≤ f) (hj : b^2 ≤ 0.206) (hk : f+k ≤ 0.53)
    (hk0 : 0 ≤ k) (hv : v^2 ≤ 1.492*k*G) (hg : 0 ≤ G) :
    (a*t+b*x+v)^2 ≤ 1.041*(t^2+x^2+G) := by
  let z := a*t+b*x+v
  have he : 2*z^2 = 2*z*a*t+2*z*b*x+2*z*v := by unfold z; ring
  have hm : 0 ≤ f := (sq_nonneg _).trans hu
  have hv' : v^2 ≤ (1.041-f-0.206)*G := by
    apply hv.trans
    exact mul_le_mul_of_nonneg_right (by linarith) hg
  have hy : 2*1.041*z*v ≤ (1.041-f-0.206)*z^2 + 1.041^2*G := by
    have hz := mul_le_mul_of_nonneg_right hv' (sq_nonneg z)
    rcases lt_or_ge 0 G with hp|hp
    · apply le_of_mul_le_mul_left _ hp
      linarith only [hz,sq_nonneg (z*v-1.041*G)]
    · have hG : G=0 := by linarith
      rw [hG,mul_zero] at hv'
      have h0 : v=0 := by nlinarith
      rw [h0,mul_zero,hG,mul_zero,add_zero]
      exact mul_nonneg (by linarith) (sq_nonneg _)
  have he' : 1.041*z^2 ≤ 1.041^2*(t^2+x^2+G) := by
    linarith only [congrArg (fun q : ℝ => 1.041*q) he,
      sq_nonneg (a*z-1.041*t),sq_nonneg (b*z-1.041*x),
      mul_le_mul_of_nonneg_right hu (sq_nonneg z),
      mul_le_mul_of_nonneg_right hj (sq_nonneg z),
      hy]
  change z^2 ≤ _
  linarith

theorem large_sos (a b v t x G : ℝ)
    (ht : 0.1 ≤ t) (ha : 0 ≤ a) (hu : a ≤ 0.265)
    (hb : 0 ≤ b) (hj : b^2 ≤ 0.268) (hx : 0 ≤ x)
    (hv0 : 0 ≤ v) (hv : v ≤ 0.859*0.057) (hg : 0 ≤ G) :
    (a*t+b*x+v)^2 ≤ 0.857*(t^2+x^2+G) := by
  have ht0 : 0 ≤ t := by linarith
  have h1 : a*t+b*x+v ≤ 0.755*t+b*x := by
    linarith only [ht,hv,mul_le_mul_of_nonneg_right hu ht0]
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  linarith only [h2,sq_nonneg (b*t-0.755*x),sq_nonneg t,sq_nonneg x,hg,
    mul_le_mul_of_nonneg_right hj (sq_nonneg t),
    mul_le_mul_of_nonneg_right hj (sq_nonneg x)]

theorem local_gram (a b v t x G k f R D A u : ℝ)
    (hu : a^2 ≤ f) (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : 0 ≤ v)
    (hx : 0 ≤ x) (hg : 0 ≤ G) (hk : 0 ≤ k)
    (hf : f ≤ 0.07) (hq : f+k ≤ 0.53)
    (hv1 : v^2 ≤ 1.492*k*G) (hv2 : v ≤ 0.859*0.057)
    (hj : t ≤ 0.1 → b^2 ≤ 0.206 ∧ 1.081 ≤ R)
    (hj' : 0.1 ≤ t → b^2 ≤ 0.268 ∧ 0.897 ≤ R)
    (hd : 0 ≤ D) (hA : t^2+x^2+G+D ≤ A)
    (hτ : u^2 ≤ (a*t+b*x+v)^2) :
    (t^2+x^2+G+D)/25 ≤ A*R-u^2 := by
  have h0 : 0 ≤ A := by linarith [sq_nonneg t,sq_nonneg x]
  rcases le_total t 0.1 with h|h
  · obtain ⟨hb',hr⟩ := hj h
    linarith only [hA,hd,hτ,mul_le_mul_of_nonneg_left hr h0,
      small_sos a b v t x G k f hu hb' hq hk hv1 hg]
  · obtain ⟨hb',hr⟩ := hj' h
    have hu' : a ≤ 0.265 := by nlinarith
    linarith only [hA,hd,hτ,mul_le_mul_of_nonneg_left hr h0,
      large_sos _ _ _ _ _ _ h ha hu' hb hb' hx hv hv2 hg]

end OrbitSOS
end OpenQuantumProblem15
