module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.ProductMotion
public import OQP15.ResidualNull

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Maximal
open PurityContact Compress

variable {n m : ℕ}

noncomputable def crossing (i : Fin n) (j : Fin m) (t : Vec n m) :=
  partialTranspose (dy (center i j) t + dy t (center i j))

theorem crossing_adj (i : Fin n) (j : Fin m) (t : Vec n m) :
    (crossing i j t).IsHermitian := by
  apply pt_hermitian
  rw [IsHermitian,conjTranspose_add,dy_adj,dy_adj,add_comm]

theorem crossing_e {i : Fin n} {j : Fin m} {t : Vec n m} (ht : Far i j t) :
    crossing i j t *ᵥ center i j = 0 := by
  funext ⟨k,l⟩
  rw [center_col]
  simp [crossing,partialTranspose,dy,vecMulVec_apply,ht.1,ht.2]

theorem crossing_X {i : Fin n} {j : Fin m} {X : Vec n m} (hx : Far i j X) (t) :
    crossing i j t *ᵥ X = 0 := by
  funext ⟨k,l⟩
  rw [mulVec,dotProduct,Pi.zero_apply]
  apply Finset.sum_eq_zero
  rintro ⟨r,s⟩ _
  by_cases hr : r = i
  · subst r; rw [hx.1,mul_zero]
  by_cases hs : s = j
  · subst s; rw [hx.2,mul_zero]
  simp [crossing,partialTranspose,dy,vecMulVec_apply,center,hr,hs]

theorem crossing_invariant {i : Fin n} {j : Fin m} {X t : Vec n m}
    (hx : Far i j X) (ht : Far i j t) (a b) :
    let U := motion (center i j) X a b
    U * crossing i j t * star U = crossing i j t := by
  let U := motion (center i j) X a b
  let J := crossing i j t
  have he : J *ᵥ center i j = 0 := crossing_e ht
  have hg : J *ᵥ X = 0 := crossing_X hx t
  have hs : Jᴴ = J := (crossing_adj i j t).eq
  have hk : J * Uᴴ = J := by
    have hu : J * Uᴴ = J := by
      unfold U
      rw [motion,conjTranspose_add,conjTranspose_add,conjTranspose_smul,conjTranspose_smul,
        conjTranspose_one,plane,turn,conjTranspose_add,conjTranspose_sub,
        dy_adj,dy_adj,dy_adj,dy_adj]
      simp [dy,Matrix.mul_add,Matrix.mul_sub,mul_vecMulVec,he,hg]
    exact hu
  have hl := congrArg Matrix.conjTranspose hk
  rw [conjTranspose_mul,conjTranspose_conjTranspose,hs] at hl
  change U * J * Uᴴ = J
  rw [hl,hk]

end Maximal
end OpenQuantumProblem15
