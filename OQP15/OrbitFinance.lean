module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.OrbitContinuous
public import OQP15.OrbitFunded

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitWeight
open RankTwo
variable {x y : V} {C : ℝ}

theorem finance_ordered (hc : 0 < C) (h : Contact x y) (ha : Aligned x y)
    (hr : 0 < C^2-(1-tailMass x)*tailMass x-C*(1-tailMass x)/2)
    (hn : tailMass x < 1) (U : Basis2)
    (hv : cost x (U.val 1) ≤ cost x (U.val 0)) :
    let a := U.val 0
    let b := U.val 1
    Funded C (tailMass x) (cost x a) (link x a) (pay C x a b) (pay C x b a) ∧
    Funded C (tailMass x) (cost x b) (link x b) (pay C x b a) (pay C x a b) := by
  obtain ⟨B,h₀,h₁⟩ := swap_basis U
  have hh := cost_sum h ha U
  have he := inputs hc h ha hr U
  have hf := inputs hc h ha hr B
  rw [h₀] at hf
  have ht : theta C x (U.val 1)=0 := hf.light (by linarith)
  have heq : 1-tailMass x-cost x (U.val 0)=cost x (U.val 1) := by linarith
  have hv' : 1-tailMass x-cost x (U.val 1)=cost x (U.val 0) := by linarith
  rw [heq] at he
  rw [hv'] at hf
  have hp := pay_positive hc h ha hr hn B
  rw [h₀,h₁] at hp
  apply paid he hv hf.overlap (pay_positive hc h ha hr hn U) hp
  · have hh' : theta C x (U.val 0)=θ C (tailMass x) (cost x (U.val 0))
        (cost x (U.val 1)) (link x (U.val 0)) := by rw [theta,heq]
    rw [← hh',pay,pay,ht,add_zero,div_one,high_swap C x (U.val 1) (U.val 0),
      div_mul_cancel₀ _ (by have hu : 0 ≤ theta C x (U.val 0) := hh'.symm ▸ he.spec.1; positivity)]
  · rw [pay,ht,add_zero,div_one,div_mul_cancel₀ _ hc.ne',high,ht]
    have hh' : theta C x (U.val 0)=θ C (tailMass x) (cost x (U.val 0))
        (cost x (U.val 1)) (link x (U.val 0)) := by rw [theta,heq]
    rw [hh']
    linarith only [hh,(minor_spec h ha).1]

theorem finance (hc : 0 < C) (h : Contact x y) (ha : Aligned x y)
    (hr : 0 < C^2-(1-tailMass x)*tailMass x-C*(1-tailMass x)/2)
    (hn : tailMass x < 1) (U : Basis2) :
    Funded C (tailMass x) (cost x (U.val 0)) (link x (U.val 0))
      (pay C x (U.val 0) (U.val 1)) (pay C x (U.val 1) (U.val 0)) := by
  rcases le_total (cost x (U.val 1)) (cost x (U.val 0)) with hle|hle
  · exact (finance_ordered hc h ha hr hn U hle).1
  obtain ⟨B,h₀,h₁⟩ := swap_basis U
  have hg := (finance_ordered hc h ha hr hn B (by rw [h₀,h₁]; exact hle)).2
  rw [h₀,h₁] at hg
  exact hg

end OrbitWeight
end OpenQuantumProblem15
