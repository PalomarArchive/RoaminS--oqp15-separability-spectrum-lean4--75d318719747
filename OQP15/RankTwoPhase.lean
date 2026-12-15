module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.OrbitPayer
public import OQP15.OrbitBridge

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace RankTwo
open OrbitWeight

def PhaseReduction : Prop :=
  ∀ x y, Contact x y → Aligned x y →
    ∃ U : Basis2,
                   let C := (Real.sqrt 2)⁻¹
                   let ξ := high C x (U.val 0) (U.val 1)
                   Fan.Blocked (tailMass x) (tailMass (trn x)) (toe x) C ξ (spread y) ∧
                    GramObstruction x y ξ

theorem side_of_phase (h : PhaseReduction) : OneSide := by
  intro x y hc ha
  obtain ⟨U,hm⟩ := h x y hc ha
  have he : ((Real.sqrt 2)⁻¹)^2=1/2 := by rw [inv_pow,Real.sq_sqrt (by norm_num)]; norm_num
  have hp := value_price (by positivity) he hc ha U
  exact ⟨_,hp,hm.1,miss_of_gram hc ha hp.nonneg hm.2⟩

theorem sufficient (h : PhaseReduction) : Bound ∧ Absolute ∧
    (let Pcan : Mat := rankOne canonicalVec1 + rankOne canonicalVec2
     let ρ₀ : Mat := (((9 + 2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹) • (1 + (Real.sqrt 2 : ℂ) • Pcan)
     ∃ δ : ℝ, 0 < δ ∧ ∀ (ρ : Mat), IsDensityMatrix ρ → IsAbsolutelyPPT ρ →
      (∃ U ∈ Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ,
        ((U * ρ * star U - ρ₀) * (U * ρ * star U - ρ₀)).trace.re < δ ^ 2) →
      IsAbsolutelySeparable ρ) :=
  reduce_three (realization_of_side (side_of_phase h))

end RankTwo
end OpenQuantumProblem15
