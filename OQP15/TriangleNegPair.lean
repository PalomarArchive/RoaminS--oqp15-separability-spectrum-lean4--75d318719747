module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleSpectrum

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr
variable {X Y Z : Vec9} {r t b : ℝ} {D : Big} {w : Idx → ℝ}

variable {x₀ y₀ z₀ : ℝ}

noncomputable def p₁ (x y z : ℝ) := -bary x y z (0,0)-1/100000
noncomputable def p₂ (x y z : ℝ) := -bary x y z (0,1)-1/100000

theorem Near.pair (h : Near x₀ y₀ z₀ w) :
    2365/10000 < p₂ x₀ y₀ z₀ ∧ p₂ x₀ y₀ z₀ ≤ p₁ x₀ y₀ z₀ ∧
    w (0,0) ≤ -p₁ x₀ y₀ z₀ ∧ w (0,1) ≤ -p₂ x₀ y₀ z₀ := by
  have ha := abs_le.mp (h.near (0,0))
  have hb := abs_le.mp (h.near (0,1))
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [p₂,bary,contactCornerW5,contactCornerV7,contactCornerV8]
    linarith only [h.hx,h.hy,h.hz,h.total]
  · norm_num [p₁,p₂,bary,contactCornerW5,contactCornerV7,contactCornerV8]
    linarith only [h.hx,h.hy,h.hz,h.total]
  · unfold p₁
    linarith only [ha.2]
  unfold p₂
  linarith only [hb.2]

noncomputable def duoV (a b : ℂ) : Vec9 := a • center 0 0 + b • center 0 1

theorem duo_size (a b : ℂ) : vn (duoV a b)^2 = ‖a‖^2+‖b‖^2 := by
  simp [vn_total,duoV,center,Pi.single_apply,Fintype.sum_prod_type,Fin.sum_univ_three]

theorem duo_qf (hD : D ∈ unitaryGroup _ ℂ) (w : Idx → ℝ) (a b : ℂ) :
    qf (modelW D w) (D *ᵥ duoV a b) = w (0,0)*‖a‖^2 + w (0,1)*‖b‖^2 := by
  rw [form_on hD]
  simp [duoV,center,Pi.single_apply,Fintype.sum_prod_type,Fin.sum_univ_three]

theorem duo_nz (hD : D ∈ unitaryGroup _ ℂ) {a b : ℂ} (hn : a ≠ 0 ∨ b ≠ 0) :
    D *ᵥ duoV a b ≠ 0 := by
  have he : 0 < vn (D *ᵥ duoV a b)^2 := by
    rw [size_on hD,duo_size]
    rcases hn with h|h <;> positivity
  intro hh
  simp [hh,vn] at he

theorem neg_first (h : Near x₀ y₀ z₀ w) (hD : D ∈ unitaryGroup _ ℂ) :
    ∃ X : Vec9, X ≠ 0 ∧ qf (modelW D w) X ≤ -p₁ x₀ y₀ z₀ * vn X^2 := by
  refine ⟨_,duo_nz hD (a:=1) (b:=0) (Or.inl one_ne_zero),?_⟩
  rw [duo_qf hD,size_on hD,duo_size]
  simpa only [norm_one,norm_zero,one_pow,zero_pow (by decide : 2 ≠ 0),mul_one,mul_zero,add_zero] using h.pair.2.2.1

theorem neg_pair (h : Near x₀ y₀ z₀ w) (hD : D ∈ unitaryGroup _ ℂ) (i : I) :
    ∃ X : Vec9, X ≠ 0 ∧ qf (modelW D w) X ≤ -p₂ x₀ y₀ z₀ * vn X^2 ∧ X (0,i)=0 := by
  obtain ⟨a,b,hn,he⟩ : ∃ a b : ℂ, (a≠0 ∨ b≠0) ∧ (D *ᵥ duoV a b) (0,i)=0 := by
    by_cases hz : D (0,i) (0,0) = 0
    · exact ⟨1,0,Or.inl one_ne_zero,by simp [duoV,center_col,hz]⟩
    refine ⟨-D (0,i) (0,1),D (0,i) (0,0),Or.inr hz,?_⟩
    rw [duoV,mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,center_col]
    ring
  refine ⟨_,duo_nz hD hn,?_,he⟩
  rw [duo_qf hD,size_on hD,duo_size,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (h.pair.2.2.1.trans (neg_le_neg h.pair.2.1)) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right h.pair.2.2.2 (sq_nonneg _))

end Triangle

end OpenQuantumProblem15
