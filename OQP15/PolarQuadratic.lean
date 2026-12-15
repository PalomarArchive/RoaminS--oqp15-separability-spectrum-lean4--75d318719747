module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FaceRegular

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Compress
open PurityContact

variable {n m : ℕ}

noncomputable def pairing (H : State n m) (x y : Vec n m) :=
  star x ⬝ᵥ H *ᵥ y

theorem pair_left (H : State n m) (x y z) (t : ℂ) :
    pairing H (x+t • y) z = pairing H x z + star t * pairing H y z := by
  rw [pairing,star_add,star_smul,add_dotProduct,smul_dotProduct,smul_eq_mul]
  rfl

theorem pair_right (H : State n m) (x y z) (t : ℂ) :
    pairing H x (y+t • z) = pairing H x y + t * pairing H x z := by
  rw [pairing,mulVec_add,Matrix.mulVec_smul,dotProduct_add,dotProduct_smul,smul_eq_mul]
  rfl

theorem linear_isolate (A B C D : ℂ) (ha : A = 0) (hd : D = 0)
    (h : ∀ t : ℂ, A + t*B + star t*(C+t*D) = 0) : B = 0 := by
  apply isolate _ C
  · simpa only [ha,hd,mul_zero,add_zero,zero_add,star_one,one_mul] using h 1
  · simpa only [ha,hd,mul_zero,add_zero,zero_add] using h Complex.I

theorem quadratic_isolate (A B C : ℂ)
    (h : ∀ t : ℂ, t^2*A+star t*t*B+star t^2*C=0) : A=0 := by
  have h1 := h 1
  have hi := h Complex.I
  have hp := h (1+Complex.I)
  simp only [star_one,star_add,Complex.star_def,Complex.conj_I] at h1 hi hp
  ring_nf at h1 hi hp
  simp only [Complex.I_sq] at hi hp
  linear_combination (norm := ring_nf) h1/4 - hi/4 - Complex.I/4*(hp-h1-hi)
  simp only [Complex.I_sq]
  ring

theorem polar_quad {H : State n m} (a b c : Vec n m)
    (ha : pairing H a a = 0) (hc : pairing H c c = 0)
    (h : ∀ t : ℂ, pairing H (a+t • b+t^2 • c) (a+t • b+t^2 • c) = 0) :
    pairing H a c = 0 := by
  apply quadratic_isolate _ (pairing H b b) (pairing H c a)
  intro t
  have hu := h t
  have hv := h (-t)
  simp only [pair_left,pair_right,star_neg,star_pow,ha,hc] at hu hv
  linear_combination hu / 2 + hv / 2

end Compress
end OpenQuantumProblem15
