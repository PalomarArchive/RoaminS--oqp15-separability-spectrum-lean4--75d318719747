module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.OrbitFailure

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitWeight
open RankTwo NormalStep PurityContact

noncomputable def tensor (U : Basis2) : State 2 3 :=
  U.val ⊗ₖ (1 : Factor)

theorem tensor_unit (U : Basis2) : tensor U ∈ unitaryGroup _ ℂ :=
  Schmidt.tensor_unit U.property (Submonoid.one_mem _)

theorem commute (U : Basis2) (A : Factor) :
    tensor U * blocks A A = blocks A A * tensor U := by
  have he : blocks A A = (1:Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ A := by
    ext ⟨i,j⟩ ⟨k,l⟩ : 2
    simp [blocks,kroneckerMap_apply,Matrix.one_apply,ite_mul]
  rw [tensor,he,← mul_kronecker_mul,← mul_kronecker_mul,one_mul,mul_one,mul_one,one_mul]

noncomputable def strip (x : V) := pair (zeroRow x) (oneRow x)

theorem rotated_strip (U : Basis2) (x : V) :
    tensor U *ᵥ strip x = pair (line x (U.val 0)) (line x (U.val 1)) := by
  funext ⟨i,j⟩
  change Schmidt.mat (tensor U *ᵥ strip x) i j=_
  rw [tensor,Schmidt.mat_action,transpose_one,Matrix.mul_one]
  fin_cases i <;> simp [Matrix.mul_apply,Fin.sum_univ_two,Schmidt.mat,line,strip,pair,zeroRow,oneRow]

theorem rotated_test (U : Basis2) (x : V) (w : Vec 2 3) :
    star (pair (line x (U.val 0)) (line x (U.val 1))) ⬝ᵥ w =
      star (strip x) ⬝ᵥ star (tensor U) *ᵥ w := by
  rw [← rotated_strip,star_mulVec,← dotProduct_mulVec]
  rfl

theorem rotated_form (U : Basis2) (A : Factor) (w : Vec 2 3) :
    star (star (tensor U) *ᵥ w) ⬝ᵥ blocks A A *ᵥ (star (tensor U) *ᵥ w) =
    star w ⬝ᵥ blocks A A *ᵥ w := by
  rw [star_mulVec,← dotProduct_mulVec,show (star (tensor U))ᴴ=tensor U from star_star _,
    mulVec_mulVec,commute, mulVec_mulVec,Matrix.mul_assoc,mem_unitaryGroup_iff.mp (tensor_unit U),
    Matrix.mul_one]

theorem rotate_success {x y : V} {A : Factor} (U : Basis2)
    (h : Success A (zeroRow x) (zeroRow y) (oneRow x) (oneRow y)) :
    Success A (line x (U.val 0)) (line y (U.val 0)) (line x (U.val 1)) (line y (U.val 1)) := by
  intro u v
  let w := star (tensor U) *ᵥ pair u v
  let a : R3 := fun i => w (0,i)
  let b : R3 := fun i => w (1,i)
  have he : pair a b=w := join_rows w
  have hh (z : V) := rotated_test U z (pair u v)
  have hi (z : V) :
      star (line z (U.val 0)) ⬝ᵥ u+star (line z (U.val 1)) ⬝ᵥ v =
        star (zeroRow z) ⬝ᵥ a+star (oneRow z) ⬝ᵥ b := by
    rw [← pair_dot,← pair_dot,he,hh]
    rfl
  have hg : star w ⬝ᵥ blocks A A *ᵥ w=star (pair u v) ⬝ᵥ blocks A A *ᵥ pair u v :=
    rotated_form U A _
  rw [← he,block_act,block_act,pair_dot,pair_dot] at hg
  rw [hi,hi]
  apply le_trans (h a b)
  exact le_of_eq (by unfold val; rw [← Complex.add_re,← Complex.add_re,hg])

end OrbitWeight
end OpenQuantumProblem15
