module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.RayleighData

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Kondra
open GurvitsBarnum GurvitsBarnum.Contr
variable {n m : ℕ}

abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

theorem entry_pair (B A : Sq n) (i j : Fin n) :
    star (fun k => B k i) ⬝ᵥ A.mulVec (fun k => B k j) = (Bᴴ*A*B) i j := by
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply,conjTranspose_apply,Matrix.mulVec,dotProduct,Pi.star_apply]

theorem entry_bound {φ : Sq m →ₗ[ℂ] Sq n} (hp : IsPositiveMap φ) (ht : (φ 1).PosDef)
    {X : Sq m} (hx : Bdd 1 X) (i j : Fin n) :
    2*(φ X i j).re ≤ (φ 1 i i).re + (φ 1 j j).re := by
  obtain ⟨B,S,hb,hbs,hsb⟩ := Witness.exists_unital_congr ht
  let ψ : Sq m →ₗ[ℂ] Sq n := (LinearMap.mulLeft ℂ S ∘ₗ LinearMap.mulRight ℂ Sᴴ) ∘ₗ φ
  have he (A) : ψ A = S * φ A * Sᴴ := by simp [ψ,Matrix.mul_assoc]
  have hψ : IsPositiveMap ψ := by
    intro A ha
    rw [he]
    exact (hp A ha).mul_mul_conjTranspose_same S
  have h1 : ψ 1 = 1 := by
    have hh : B * Sᴴ = 1 := by simpa using congrArg conjTranspose hsb
    rw [he,hb,← Matrix.mul_assoc,hsb,one_mul,hh]
  have hh : Bᴴ * ψ X * B = φ X := by
    have hh' : Sᴴ * B = 1 := by simpa using congrArg conjTranspose hbs
    rw [he,← Matrix.mul_assoc,← Matrix.mul_assoc,hbs,one_mul,Matrix.mul_assoc,hh',mul_one]
  let u := fun k => B k i
  let v := fun k => B k j
  have hi : vn u ^ 2 = (φ 1 i i).re := by
    rw [vn_sq,hb]
    simpa only [one_mulVec,mul_one] using congrArg Complex.re (entry_pair B 1 i i)
  have hj : vn v ^ 2 = (φ 1 j j).re := by
    rw [vn_sq,hb]
    simpa only [one_mulVec,mul_one] using congrArg Complex.re (entry_pair B 1 j j)
  have hv := (Complex.re_le_norm _).trans (hψ.bdd_map h1 hx u v)
  rw [entry_pair,hh,one_mul] at hv
  nlinarith only [hi,hj,hv,sq_nonneg (vn u-vn v)]

open PurityContact

theorem choi_shift (W : State n m) (t : ℝ) (X : Sq m) (i j : Fin n) :
    (choiMap (W + (t:ℂ) • 1) X i j).re =
    (choiMap W X i j).re + t * (choiMap (1 : State n m) X i j).re := by
  rw [choiMap_add,Matrix.add_apply,Complex.add_re,← Complex.re_ofReal_mul]
  simp only [choiMap_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem choi_bound (hm : 0 < m) {W : State n m} (hw : IsProductPositive W)
    {X : Sq m} (hx : Bdd 1 X) (i j : Fin n) :
    2*(choiMap W X i j).re ≤ (choiMap W 1 i i).re + (choiMap W 1 j j).re := by
  let G (A : State n m) :=
    (choiMap A 1 i i).re + (choiMap A 1 j j).re - 2*(choiMap A X i j).re
  apply sub_nonneg.mp
  apply Witness.nonneg_of_forall_pos_add _ (G 1)
  intro ε hε
  have hc : (0 : ℂ) < (ε : ℂ) * (Fintype.card (Fin m) : ℂ) := by
    rw [Fintype.card_fin]
    exact_mod_cast (show 0 < ε*(m:ℝ) by positivity)
  have hT : (choiMap (W + (ε:ℂ) • 1) 1).PosDef := by
    rw [choiMap_one_add_smul_one]
    exact PosDef.posSemidef_add (choiMap_posSemidef hw.1 hw.2 PosSemidef.one)
      (PosDef.one.smul hc)
  have ha := Witness.posSemidef_smul_one (ν := Fin n × Fin m) ε hε.le
  have hp : IsPositiveMap (choiMap (W + (ε:ℂ) • 1)) := fun _ h =>
    choiMap_posSemidef (hw.1.add ha.isHermitian)
      (IsBlockPositive.add hw.2 (IsBlockPositive.of_posSemidef ha)) h
  have hh := entry_bound hp hT hx i j
  rw [choi_shift,choi_shift,choi_shift] at hh
  unfold G
  linarith

end Kondra

end OpenQuantumProblem15
