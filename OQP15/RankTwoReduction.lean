module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.RankTwoAdapted
public import OQP15.RankTwoInward
public import OQP15.FanScalar

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace RankTwo
open PurityContact _root_.OpenQuantumProblem15.Maximal OrbitVariation

def Constraints (X Y Z : ℝ) : Prop :=
  let C := (Real.sqrt 2)⁻¹
  ∃ t ξ ξ' μ₁ μ f F d α f' F' d' α' : ℝ,
    Fan.Price X Y Z C ξ μ₁ ∧ Fan.Price Y X Z C ξ' μ ∧ 0 ≤ t ∧ t ≤ 1/2 ∧
    Fan.Blocked X Y Z C ξ t ∧ Fan.Blocked Y X Z C ξ' t ∧
    OrbitSOS.Obstacle X Y Z C ξ t μ f F d α ∧
    OrbitSOS.Obstacle Y X Z C ξ' t μ₁ f' F' d' α'

def Realization : Prop :=
  ∀ x y, Contact x y → Aligned x y →
    Constraints (‖x (2,0)‖^2+‖x (2,2)‖^2) (‖x (0,2)‖^2+‖x (2,2)‖^2) (‖x (2,2)‖^2)

theorem aligned_of_realization (h : Realization) : AlignedDrop := by
  intro x y hc ha
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hp,hq,ht,ht',hb,hb',ho,ho'⟩ := h x y hc ha
  have he : ((Real.sqrt 2)⁻¹)^2 = 1/2 := by rw [inv_pow,Real.sq_sqrt (by norm_num)]; norm_num
  have hg := Fan.scalar_contact (sq_nonneg _) (le_add_of_nonneg_left (sq_nonneg _))
    (le_add_of_nonneg_left (sq_nonneg _)) (by
      linarith only [unit_sum hc.frame.le,sq_nonneg ‖x (0,0)‖,sq_nonneg ‖x (0,1)‖,
        sq_nonneg ‖x (1,0)‖,sq_nonneg ‖x (1,1)‖,sq_nonneg ‖x (1,2)‖,sq_nonneg ‖x (2,1)‖])
    (by positivity) he hp hq ht ht' hb hb' ho ho'
  obtain ⟨hx,hy,_,_,_,hz⟩ := hg
  constructor <;> linarith only [hx,hy,hz]

theorem reduce_three (h : Realization) : Bound ∧ Absolute ∧
    (let Pcan : Mat := rankOne canonicalVec1 + rankOne canonicalVec2
     let ρ₀ : Mat := (((9 + 2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹) • (1 + (Real.sqrt 2 : ℂ) • Pcan)
     ∃ δ : ℝ, 0 < δ ∧ ∀ (ρ : Mat), IsDensityMatrix ρ → IsAbsolutelyPPT ρ →
      (∃ U ∈ Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ,
        ((U * ρ * star U - ρ₀) * (U * ρ * star U - ρ₀)).trace.re < δ ^ 2) →
      IsAbsolutelySeparable ρ) := by
  have hc := classified (equal_of_drop (aligned_of_realization h))
  have hb := bound_of_classification hc
  exact ⟨hb,duality.mp hb,critical_of_classification hc hb⟩

end RankTwo
end OpenQuantumProblem15
