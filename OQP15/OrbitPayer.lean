module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.OrbitBasis
public import OQP15.OrbitPrice

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitWeight
open RankTwo

noncomputable def cost (x : V) (a : R2) := lengthSq (line x a)
noncomputable def theta (C : ℝ) (x : V) (a : R2) :=
  θ C (tailMass x) (cost x a) (1-tailMass x-cost x a) (link x a)
noncomputable def high (C : ℝ) (x : V) (a b : R2) :=
  1-tailMass x-smallRoot x+cost x b*theta C x a+cost x a*theta C x b
noncomputable def pay (C : ℝ) (x : V) (a b : R2) :=
  high C x a b / C / (1+theta C x b)

variable {x y : V}

theorem cost_sum (h : Contact x y) (ha : Aligned x y) (U : Basis2) :
    cost x (U.val 0)+cost x (U.val 1)=1-tailMass x := by
  have he := unit_sum h.frame.le
  rw [ha.2.1,ha.2.2,norm_zero] at he
  unfold cost
  rw [line_pair]
  unfold width tailMass
  rw [ha.2.2,norm_zero]
  linarith only [he]

theorem cost_nn (x : V) (a : R2) : 0 ≤ cost x a := by unfold cost lengthSq; positivity

theorem swap_basis (U : Basis2) :
    ∃ B : Basis2, B.val 0=U.val 1 ∧ B.val 1=U.val 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := fun i => U.val (if i=0 then 1 else 0)
  have he : A ∈ unitaryGroup _ ℂ := by
    apply mem_unitaryGroup_iff.mpr
    ext i j : 2
    have hh (a b : Fin 2) := congrArg (fun Q : Matrix (Fin 2) (Fin 2) ℂ => Q a b)
      (mem_unitaryGroup_iff.mp U.property)
    have hr := hh (if i=0 then 1 else 0) (if j=0 then 1 else 0)
    rw [Matrix.mul_apply]
    simp only [Matrix.star_apply]
    fin_cases i <;> fin_cases j <;>
      simpa [A,Matrix.mul_apply,Matrix.star_apply,Matrix.one_apply] using hr
  exact ⟨⟨A,he⟩,rfl,rfl⟩

theorem inputs {C : ℝ} (hc : 0 < C) (h : Contact x y) (ha : Aligned x y)
    (hr : 0 < C^2-(1-tailMass x)*tailMass x-C*(1-tailMass x)/2)
    (U : Basis2) :
    Inputs C (tailMass x) (cost x (U.val 0)) (1-tailMass x-cost x (U.val 0)) (link x (U.val 0)) := by
  have hs := cost_sum h ha U
  have hu := (link_overlap h ha U).1
  change link x (U.val 0)+tailMass x*cost x (U.val 1) ≤ _ at hu
  rw [show 1-tailMass x-cost x (U.val 0)=cost x (U.val 1) by linarith]
  refine ⟨hc,by unfold tailMass; positivity,cost_nn _ _,cost_nn _ _,sq_nonneg _,?_,?_⟩
  · rw [← hs] at hu
    linarith only [hu]
  · rwa [hs]

theorem value_price {C : ℝ} (hc : 0 < C) (hC : C^2=1/2) (h : Contact x y)
    (ha : Aligned x y) (U : Basis2) :
    Fan.Price (tailMass x) (tailMass (trn x)) (toe x) C (high C x (U.val 0) (U.val 1))
      (smallRoot x) := by
  have hr := compatible (u:=1-tailMass x) (v:=0) hc hC (by ring : 1-tailMass x+0=1-tailMass x)
  rw [add_zero] at hr
  obtain ⟨B,h₀,h₁⟩ := swap_basis U
  have hx := inputs hc h ha hr U
  have hy := inputs hc h ha hr B
  rw [h₀] at hy
  have he := cost_sum h ha U
  have ha₁ : 1-tailMass x-cost x (U.val 0)=cost x (U.val 1) := by linarith
  have ha₂ : 1-tailMass x-cost x (U.val 1)=cost x (U.val 0) := by linarith
  obtain ⟨hm,hm',_⟩ := minor_spec h ha
  have H₁ : 0 ≤ theta C x (U.val 0) := hx.spec.1
  have H₂ : 0 ≤ theta C x (U.val 1) := hy.spec.1
  have hn : 0 ≤ high C x (U.val 0) (U.val 1) := by
    unfold high
    linarith only [hm,hm',mul_nonneg (cost_nn x (U.val 1)) H₁,mul_nonneg (cost_nn x (U.val 0)) H₂]
  rcases le_total (cost x (U.val 1)) (cost x (U.val 0)) with hle|hle
  · have hz : theta C x (U.val 1)=0 := hy.light (by rw [ha₂]; exact hle)
    have ho := link_overlap h ha U
    change Fan.Overlap _ _ _ (cost x (U.val 1)) _ at ho
    apply hx.price (by linarith) (ha₁.symm ▸ ho) hn hm hm'
    unfold high
    rw [hz]
    change _ ≤ 1-tailMass x+_ * theta C x (U.val 0)-_
    rw [ha₁]
    linarith
  · have hz : theta C x (U.val 0)=0 := hx.light (by rw [ha₁]; exact hle)
    have ho := link_overlap h ha B
    rw [h₀,h₁] at ho
    change Fan.Overlap _ _ _ (cost x (U.val 0)) _ at ho
    apply hy.price (by linarith) (ha₂.symm ▸ ho) hn hm hm'
    unfold high
    rw [hz]
    change _ ≤ 1-tailMass x+_ * theta C x (U.val 1)-_
    rw [ha₂]
    linarith

end OrbitWeight
end OpenQuantumProblem15
