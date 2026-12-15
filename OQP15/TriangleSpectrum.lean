module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleSchur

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

theorem Near.high (h : Near x₀ y₀ z₀ w) : 5334/10000 ≤ w (2,2) := by
  have he := abs_le.mp (h.near (2,2))
  norm_num [bary,contactCornerW5,contactCornerV7,contactCornerV8] at he
  linarith only [he.1,h.hx,h.hy,h.hz,h.total]

theorem Near.low (h : Near x₀ y₀ z₀ w) (i : Idx) (hi : i≠(0,0)) (hj : i≠(0,1)) :
    -third x₀ y₀ z₀ ≤ w i := by
  have he := abs_le.mp (h.near i)
  have ht := h.total
  have hx := h.hx
  have hy := h.hy
  have hz := h.hz
  rcases i with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    first | exact False.elim (hi rfl) | exact False.elim (hj rfl) |
      (norm_num [third,bary,contactCornerW5,contactCornerV7,contactCornerV8] at he ⊢; linarith)

theorem form_model (D : Big) (w : Idx → ℝ) (X : Vec9) :
    qf (modelW D w) X = ∑ i, w i * ‖(Dᴴ *ᵥ X) i‖^2 := by
  rw [qf,modelW,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,show star X ᵥ* D = star (Dᴴ *ᵥ X) by rw [star_mulVec,conjTranspose_conjTranspose],Matrix.star_eq_conjTranspose]
  rw [dotProduct,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply,mulVec_diagonal,← mul_assoc,mul_comm (star _),mul_assoc,Complex.star_def,
    Complex.conj_mul',← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]

theorem form_on (hD : D ∈ unitaryGroup _ ℂ) (w : Idx → ℝ) (X : Vec9) :
    qf (modelW D w) (D *ᵥ X) = ∑ i, w i*‖X i‖^2 := by
  rw [form_model,mulVec_mulVec,show Dᴴ*D = 1 from mem_unitaryGroup_iff'.mp hD,one_mulVec]

theorem size_on (hD : D ∈ unitaryGroup _ ℂ) (X : Vec9) : vn (D *ᵥ X)^2 = vn X^2 := by
  rw [vn_sq,move_inner hD,vn_sq]

theorem large_vector (h : Near x₀ y₀ z₀ w) (hD : D ∈ unitaryGroup _ ℂ) :
    ∃ X : Vec9, X ≠ 0 ∧ 5334/10000 * vn X^2 ≤ qf (modelW D w) X := by
  have he : vn (D *ᵥ center 2 2)^2 = 1 := by
    rw [size_on hD,vn_unit (center_unit _ _),one_pow]
  refine ⟨D *ᵥ center 2 2,fun hf => ?_,?_⟩
  · simp [hf,vn] at he
  rw [he,mul_one,form_on hD]
  simp [center,Pi.single_apply,apply_ite (norm : ℂ → ℝ),ite_pow,mul_ite]
  exact h.high

theorem two_complement (h : Near x₀ y₀ z₀ w) (hD : D ∈ unitaryGroup _ ℂ)
    (X : Vec9) (h0 : (Dᴴ *ᵥ X) (0,0) = 0) (h1 : (Dᴴ *ᵥ X) (0,1) = 0) :
    -third x₀ y₀ z₀ * vn X^2 ≤ qf (modelW D w) X := by
  have hh : Dᴴ ∈ unitaryGroup _ ℂ := by
    rw [mem_unitaryGroup_iff]
    change Dᴴ * (Dᴴ)ᴴ = 1
    rw [conjTranspose_conjTranspose]
    exact mem_unitaryGroup_iff'.mp hD
  rw [form_model,← size_on hh,vn_total,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i=(0,0)
  · simp [hi,h0]
  by_cases hj : i=(0,1)
  · simp [hj,h1]
  exact mul_le_mul_of_nonneg_right (h.low i hi hj) (sq_nonneg _)

end Triangle

end OpenQuantumProblem15
