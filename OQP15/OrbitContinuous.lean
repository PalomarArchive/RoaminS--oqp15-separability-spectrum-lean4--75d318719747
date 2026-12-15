module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.OrbitPayer

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitWeight
open RankTwo

variable {x y : V} {C : ℝ}

theorem theta_smul (C : ℝ) (x : V) (a : R2) {s : ℂ} (hs : ‖s‖=1) :
    theta C x (s • a)=theta C x a := by
  unfold theta cost
  rw [line_smul,unit_length _ hs,unit_link _ _ hs]

theorem high_swap (C : ℝ) (x : V) (a b : R2) :
    high C x b a=high C x a b := by unfold high; ring

theorem pay_smul (C : ℝ) (x : V) (a b : R2) {s t : ℂ} (hs : ‖s‖=1) (ht : ‖t‖=1) :
    pay C x (s • a) (t • b) = pay C x a b := by
  unfold pay high cost
  rw [theta_smul _ _ _ hs,theta_smul _ _ _ ht,line_smul,line_smul,
    unit_length _ ht,unit_length _ hs]

theorem pay_positive (hc : 0 < C) (h : Contact x y) (ha : Aligned x y)
    (hr : 0 < C^2-(1-tailMass x)*tailMass x-C*(1-tailMass x)/2)
    (hn : tailMass x < 1) (U : Basis2) : 0 < pay C x (U.val 0) (U.val 1) := by
  obtain ⟨B,h₀,_⟩ := swap_basis U
  have H₁ : 0 ≤ theta C x (U.val 0) := (inputs hc h ha hr U).spec.1
  have H₂ : 0 ≤ theta C x (U.val 1) := by rw [← h₀]; exact (inputs hc h ha hr B).spec.1
  have hd : 0 < 1-tailMass x-smallRoot x := by linarith only [hn,(minor_spec h ha).2.1]
  have hp := cost_nn x (U.val 0)
  have hq := cost_nn x (U.val 1)
  unfold pay high
  positivity

theorem continuous_cost (x : V) : Continuous (cost x) :=
  length_continuous.comp (line_continuous x)

theorem row_cts (i : Fin 2) : Continuous (fun U : Basis2 => U.val i) :=
  continuous_pi fun j => continuous_subtype_val.matrix_elem i j

theorem theta_cts (hc : 0 < C) (h : Contact x y) (ha : Aligned x y)
    (hr : 0 < C^2-(1-tailMass x)*tailMass x-C*(1-tailMass x)/2)
    (i : Fin 2) : Continuous (fun U : Basis2 => theta C x (U.val i)) ∧
      ∀ U : Basis2, 0 ≤ theta C x (U.val i) := by
  have hh (U : Basis2) : Inputs C (tailMass x) (cost x (U.val i))
      (1-tailMass x-cost x (U.val i)) (link x (U.val i)) := by
    fin_cases i
    · exact inputs hc h ha hr U
    · obtain ⟨B,h₀,_⟩ := swap_basis U
      have hb := inputs hc h ha hr B
      rw [h₀] at hb
      exact hb
  have hu := (continuous_cost x).comp (row_cts i)
  have hv := (link_continuous x).comp (row_cts i)
  refine ⟨?_,fun U => (hh U).spec.1⟩
  exact continuous_θ continuous_const continuous_const hu (continuous_const.sub hu) hv
    (fun _ => hc) (fun U => sub_pos.mp (hh U).H)

theorem pay_cts (hc : 0 < C) (h : Contact x y) (ha : Aligned x y)
    (hr : 0 < C^2-(1-tailMass x)*tailMass x-C*(1-tailMass x)/2) (i j : Fin 2) :
    Continuous (fun U : Basis2 => pay C x (U.val i) (U.val j)) := by
  obtain ⟨hi,_⟩ := theta_cts hc h ha hr i
  obtain ⟨hj,hn⟩ := theta_cts hc h ha hr j
  have h₀ := (continuous_cost x).comp (row_cts i)
  have h₁ := (continuous_cost x).comp (row_cts j)
  unfold pay high
  exact (((continuous_const.add (h₁.mul hi)).add (h₀.mul hj)).div_const _).div
    (continuous_const.add hj) (fun U => by linarith [hn U])

end OrbitWeight
end OpenQuantumProblem15
