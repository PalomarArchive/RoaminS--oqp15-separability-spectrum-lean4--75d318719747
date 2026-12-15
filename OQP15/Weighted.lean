module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.Twirl

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.Pair

variable {N M : Type} [Fintype N] [Fintype M]

set_option maxHeartbeats 800000 in
theorem weighted_triple (a b e : N → ℂ) (c d f : M → ℂ)
    (s t : ℂ) (hs : s ≠ 0) (ht : t ≠ 0) :
    Generated (dyad (prod a c + prod b d + prod e f) +
      (Complex.normSq s/Complex.normSq t) • dyad (prod a d) +
      (Complex.normSq t/Complex.normSq s) • dyad (prod b c) +
      Complex.normSq s • dyad (prod a f) +
      Complex.normSq t • dyad (prod b f) +
      (Complex.normSq s)⁻¹ • dyad (prod e c) +
      (Complex.normSq t)⁻¹ • dyad (prod e d)) := by
  have K := triple_generated (s • a) (t • b) ((1:ℂ) • e)
    (s⁻¹ • c) ((-t⁻¹) • d) ((-1:ℂ) • f)
  simp only [prod_scale] at K
  simp only [mul_neg,mul_inv_cancel₀ hs,mul_inv_cancel₀ ht,
    one_mul,mul_one,neg_smul,one_smul,sub_neg_eq_add] at K
  have eq : ∀ v : N × M → ℂ, dyad (-v) = dyad v := by
    intro v
    ext i j
    simp
  simp only [eq,dyad_scale,map_mul,map_inv₀,div_eq_mul_inv] at K ⊢
  exact K

theorem weighted_test (a b e : N → ℂ) (c d f : M → ℂ)
    (s t : ℂ) (hs : s ≠ 0) (ht : t ≠ 0)
    {W : Matrix (N × M) (N × M) ℂ} (hw : Contact.PositiveProducts W) :
    0 ≤ (W * (dyad (prod a c + prod b d + prod e f) +
      (Complex.normSq s/Complex.normSq t) • dyad (prod a d) +
      (Complex.normSq t/Complex.normSq s) • dyad (prod b c) +
      Complex.normSq s • dyad (prod a f) +
      Complex.normSq t • dyad (prod b f) +
      (Complex.normSq s)⁻¹ • dyad (prod e c) +
      (Complex.normSq t)⁻¹ • dyad (prod e d))).trace.re :=
  (weighted_triple a b e c d f s t hs ht).test hw

end OpenQuantumProblem15.Pair
