module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.MaximumRows
public import OQP15.AxisReduction

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Maximal
open PurityContact Compress
variable {n m : ℕ}

noncomputable def center (i : Fin n) (j : Fin m) : Vec n m := Pi.single (i,j) 1

def Far (i : Fin n) (j : Fin m) (x : Vec n m) :=
  (∀ l, x (i,l) = 0) ∧ ∀ k, x (k,j) = 0

theorem center_unit (i : Fin n) (j : Fin m) :
    star (center i j) ⬝ᵥ center i j = 1 := by
  simp [center,dotProduct,Pi.single_apply,apply_ite (star : ℂ → ℂ)]

theorem coordinate (i : Fin n) (j : Fin m) (v : Vec n m) :
    star (center i j) ⬝ᵥ v = v (i,j) := by
  simp [center,dotProduct,Pi.single_apply,apply_ite (star : ℂ → ℂ),ite_mul]

theorem center_col (A : State n m) (i j k) : (A *ᵥ center i j) k = A k (i,j) := by
  simp [center,mulVec,dotProduct,Pi.single_apply,mul_ite]

theorem far_col {W : State n m} {i : Fin n} {j : Fin m} (hw : W.IsHermitian)
    (hp : Peaked W i j) (hc : W (i,j) (i,j) = 1) :
    Far i j (W *ᵥ center i j - center i j) ∧
    Far i j (partialTranspose W *ᵥ center i j - center i j) := by
  obtain ⟨hl,hr⟩ := first_order hw hp
  have hh (k) (hk : k ≠ j) : W (i,j) (i,k) = 0 := by
    rw [← hw.apply,hl k hk,star_zero]
  constructor
  · constructor
    · intro k
      rw [Pi.sub_apply,center_col]
      by_cases h : k = j
      · subst k; simp [center,hc]
      simp [center,h,hl k h]
    · intro l
      rw [Pi.sub_apply,center_col]
      by_cases h : l = i
      · subst l; simp [center,hc]
      simp [center,h,hr l h]
  · constructor
    · intro k
      rw [Pi.sub_apply,center_col]
      by_cases h : k = j
      · subst k; simp [center,hc,partialTranspose]
      simp [center,h,partialTranspose,hh k h]
    · intro l
      rw [Pi.sub_apply,center_col]
      by_cases h : l = i
      · subst l; simp [center,hc,partialTranspose]
      simp [center,h,partialTranspose,hr l h]

noncomputable def proj (x : Vec n m) : State n m := vecMulVec x (star x)

noncomputable def remnant (i : Fin n) (j : Fin m) (W : State n m) (x t : Vec n m) :=
  W - proj (center i j + x) - partialTranspose (proj (center i j + t)) + proj (center i j)

theorem proj_col {x : Vec n m} {i j} (h : Far i j x) :
    proj (center i j + x) *ᵥ center i j = center i j + x := by
  have he : star x ⬝ᵥ center i j = 0 := by
    simp [center,Pi.single_apply,dotProduct,mul_ite,h.1]
  rw [proj,dyad_vec,star_add,add_dotProduct,center_unit,he,add_zero,one_smul]

theorem pt_proj_col {x : Vec n m} {i j} (h : Far i j x) :
    partialTranspose (proj (center i j + x)) *ᵥ center i j = center i j := by
  funext ⟨k,l⟩
  rw [center_col]
  simp [proj,partialTranspose,vecMulVec_apply,h.1,h.2,center,Pi.single_apply,ite_and,
    mul_ite]
  split_ifs <;> rfl

end Maximal
end OpenQuantumProblem15
