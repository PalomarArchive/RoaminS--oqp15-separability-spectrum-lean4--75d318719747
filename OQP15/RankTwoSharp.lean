module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.OrbitBlocked

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
theorem bp_two_smallest_eig_sum_3x3
    (W : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)
    (hW : IsProductPositive W) (htr : W.trace = 1)
    (v₁ v₂ : Fin 3 × Fin 3 → ℂ)
    (hv₁ : (star v₁ ⬝ᵥ v₁) = 1) (hv₂ : (star v₂ ⬝ᵥ v₂) = 1) (horth : (star v₁ ⬝ᵥ v₂) = 0) :
    -(Real.sqrt 2)⁻¹ ≤
      (star v₁ ⬝ᵥ W.mulVec v₁).re + (star v₂ ⬝ᵥ W.mulVec v₂).re := by
  refine (RankTwo.sufficient RankTwo.phase_proof).1 W hW htr v₁ v₂ ⟨hv₁,hv₂,horth,?_⟩
  rw [Kondra.dot_flip,horth,star_zero]

theorem rank_two_two_level_as_3x3
    (P : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)
    (hPh : P.IsHermitian) (hPi : P * P = P) (hPtr : P.trace = 2)
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ Real.sqrt 2) :
    IsAbsolutelySeparable (((9 + 2 * x : ℝ) : ℂ)⁻¹ • (1 + (x : ℂ) • P)) :=
  (RankTwo.sufficient RankTwo.phase_proof).2.1 P hPh hPi hPtr x hx0 hx1

theorem rank_two_critical_spectral_nbhd_as :
    let Pcan : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
      rankOne canonicalVec1 + rankOne canonicalVec2
    let ρ₀ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
      (((9 + 2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹) • (1 + (Real.sqrt 2 : ℂ) • Pcan)
    ∃ δ : ℝ, 0 < δ ∧ ∀ (ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ),
      IsDensityMatrix ρ → IsAbsolutelyPPT ρ →
      (∃ U ∈ Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ,
        ((U * ρ * star U - ρ₀) * (U * ρ * star U - ρ₀)).trace.re < δ ^ 2) →
      IsAbsolutelySeparable ρ := (RankTwo.sufficient RankTwo.phase_proof).2.2
end OpenQuantumProblem15
