module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.ProductResidual

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Maximal
open PurityContact Compress
variable {n m : ℕ}

noncomputable def dy (x y : Vec n m) := vecMulVec x (star y)

theorem dy_vec (x y u : Vec n m) : dy x y *ᵥ u = (star y ⬝ᵥ u) • x := by
  ext i
  simp only [mulVec,dotProduct,dy,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem dy_mul (x y u v : Vec n m) : dy x y * dy u v = (star y ⬝ᵥ u) • dy x v := by
  unfold dy
  rw [mul_vecMulVec]
  change vecMulVec (dy x y *ᵥ u) (star v) = _
  rw [dy_vec]
  ext i j : 2
  simp only [vecMulVec_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem dy_adj (x y : Vec n m) : (dy x y)ᴴ = dy y x := by
  ext i j : 2
  simp [dy,conjTranspose_apply,vecMulVec_apply,mul_comm]

noncomputable def plane (e X : Vec n m) := dy e e + dy X X
noncomputable def turn (e X : Vec n m) := dy X e - dy e X

structure Frame (e X : Vec n m) : Prop where
  le : star e ⬝ᵥ e = 1
  ri : star X ⬝ᵥ X = 1
  lr : star e ⬝ᵥ X = 0
  rl : star X ⬝ᵥ e = 0

theorem far_frame {X : Vec n m} {i j} (hx : Far i j X) (hu : star X ⬝ᵥ X = 1) :
    Frame (center i j) X := by
  refine ⟨center_unit _ _,hu,?_,?_⟩
  · rw [coordinate,hx.1]
  · simp [center,dotProduct,Pi.single_apply,mul_ite,hx.1]

theorem plane_mul {e X : Vec n m} (h : Frame e X) :
    plane e X * plane e X = plane e X ∧ turn e X * turn e X = -plane e X ∧
    plane e X * turn e X = turn e X ∧ turn e X * plane e X = turn e X := by
  simp only [plane,turn,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,
    dy_mul,h.le,h.ri,h.lr,h.rl,one_smul,zero_smul]
  refine ⟨?_,?_,?_,?_⟩ <;> abel

noncomputable def motion (e X : Vec n m) (a b : ℝ) : State n m :=
  1 + (a:ℂ) • plane e X + (b:ℂ) • turn e X

theorem motion_unitary {e X : Vec n m} (h : Frame e X) {a b : ℝ}
    (hab : 2*a + a^2 + b^2 = 0) : motion e X a b ∈ unitaryGroup _ ℂ := by
  obtain ⟨hp,ht,hl,hr⟩ := plane_mul h
  have he : (plane e X)ᴴ = plane e X := by rw [plane,conjTranspose_add,dy_adj,dy_adj]
  have hk : (turn e X)ᴴ = -turn e X := by rw [turn,conjTranspose_sub,dy_adj,dy_adj,neg_sub]
  rw [mem_unitaryGroup_iff']
  change (motion e X a b)ᴴ * motion e X a b = 1
  have hc : (2*(a:ℂ) + (a:ℂ)^2 + (b:ℂ)^2) • plane e X = 0 := by
    rw [show 2*(a:ℂ) + (a:ℂ)^2 + (b:ℂ)^2 = 0 by exact_mod_cast hab,zero_smul]
  simp only [motion,conjTranspose_add,conjTranspose_one,conjTranspose_smul,he,hk,
    Complex.star_def,Complex.conj_ofReal,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,Matrix.neg_mul,hp,ht,hl,hr,
    neg_neg,smul_neg]
  ext i j : 2
  have hh := congrArg (fun M : State n m => M i j) hc
  simp only [Matrix.add_apply,Matrix.neg_apply,Matrix.smul_apply,Matrix.zero_apply,smul_eq_mul] at hh ⊢
  linear_combination hh

end Maximal
end OpenQuantumProblem15
