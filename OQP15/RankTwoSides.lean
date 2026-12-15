module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.RankTwoMinor
public import OQP15.RankTwoReduction

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace RankTwo
open PurityContact OrbitSOS OrbitWeight

noncomputable def corner (x : V) := 1-tailMass x-tailMass (trn x)+toe x
noncomputable def offset (x : V) :=
  Real.sqrt ((tailMass x-toe x)*toe x*(tailMass (trn x)-toe x))

theorem corner_nonneg {x y : V} (h : Contact x y) : 0 ≤ corner x := by
  change 0 ≤ 1-(‖x (2,0)‖^2+‖x (2,2)‖^2)-(‖x (0,2)‖^2+‖x (2,2)‖^2)+‖x (2,2)‖^2
  linarith only [unit_sum h.frame.le,sq_nonneg ‖x (0,0)‖,sq_nonneg ‖x (0,1)‖,
    sq_nonneg ‖x (1,0)‖,sq_nonneg ‖x (1,1)‖,sq_nonneg ‖x (1,2)‖,sq_nonneg ‖x (2,1)‖]

def Miss (x y : V) (ξ : ℝ) : Prop :=
  let X := tailMass x
  let Y := tailMass (trn x)
  let Z := toe x
  let C := (Real.sqrt 2)⁻¹
  let t := spread y
  let f := side x
  let F := Real.sqrt (corner x)
  let d := offset x
  let α := Real.sqrt (corner x*(1-4*t^2))
  ∀ z η : ℝ, ξ ≤ η → η ≤ z → z*X < 1/2 → 0 < den Z z →
    0 < 2-C*(Y-Z)/den Z z → 0 < jointR X Y Z C F d t z →
    0 ≤ leftGap X Z t η →
    (jointR X Y Z C F d t z+toll X Z C η*f)*leftGap X Z t η ≤
      (α*t+Real.sqrt ((toll X Z C z)^2*f*(1/2+t))+cross Z d z)^2

def OneSide : Prop := ∀ x y, Contact x y → Aligned x y →
  ∃ ξ : ℝ, Fan.Price (tailMass x) (tailMass (trn x)) (toe x) (Real.sqrt 2)⁻¹ ξ (smallRoot x) ∧
    Fan.Blocked (tailMass x) (tailMass (trn x)) (toe x) (Real.sqrt 2)⁻¹ ξ (spread y) ∧ Miss x y ξ

theorem attach {x y : V} (h : Contact x y) (ha : Aligned x y) {ξ : ℝ} (hm : Miss x y ξ) :
    ∃ F d α, Obstacle (tailMass x) (tailMass (trn x)) (toe x) (Real.sqrt 2)⁻¹ ξ
      (spread y) (smallRoot (trn x)) (side x) F d α := by
  obtain ⟨ht,hu,_⟩ := spread_bounds h ha
  have hh : 0 ≤ 1-4*(spread y)^2 := by nlinarith
  have he := corner_nonneg h
  have hz : 0 ≤ toe x := sq_nonneg _
  have hx : 0 ≤ tailMass x-toe x := sub_nonneg.mpr (le_add_of_nonneg_left (sq_nonneg _))
  have hy : 0 ≤ tailMass (trn x)-toe x := sub_nonneg.mpr (le_add_of_nonneg_left (sq_nonneg _))
  refine ⟨Real.sqrt (corner x),offset x,Real.sqrt (corner x*(1-4*(spread y)^2)),
    add_nonneg (sq_nonneg _) (sq_nonneg _),col_budget h ha,?_,
    Real.sq_sqrt (mul_nonneg (mul_nonneg hx hz) hy),Real.sqrt_nonneg _,Real.sqrt_nonneg _,
    Real.sqrt_nonneg _,(Real.sq_sqrt (mul_nonneg he hh)).le,hm⟩
  rw [Real.sq_sqrt he]
  unfold corner
  ring

theorem realization_of_side (hs : OneSide) : Realization := by
  intro x y h ha
  obtain ⟨ξ,hp,hb,hm⟩ := hs x y h ha
  have h' := trn_contact h
  have ha' := trn_aligned ha
  obtain ⟨ξ',hp',hb',hm'⟩ := hs _ _ h' ha'
  obtain ⟨F,d,α,ho⟩ := attach h ha hm
  obtain ⟨F',d',α',ho'⟩ := attach h' ha' hm'
  have he : spread (trn y)=spread y := by rw [spread,trn_area]; rfl
  rw [he] at hb' ho'
  exact ⟨spread y,ξ,ξ',smallRoot x,smallRoot (trn x),side x,F,d,α,side (trn x),F',d',α',
    hp,hp',(spread_bounds h ha).1,(spread_bounds h ha).2.1,hb,hb',ho,ho'⟩

end RankTwo
end OpenQuantumProblem15
