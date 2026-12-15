module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.RankTwoCanonical

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace RankTwo
open PurityContact _root_.OpenQuantumProblem15.Maximal OrbitVariation

structure Contact (x y : V) : Prop where
  frame : Frame x y
  supporting : ∃ W : Mat, IsProductPositive W ∧ W.trace = 1 ∧
    (form W x).re+(form W y).re = -(Real.sqrt 2)⁻¹

variable {x y u v : V} {A B : Factor}

theorem Contact.change (h : Contact x y) (hf : Frame u v)
    (he : proj x+proj y=proj u+proj v) : Contact u v := by
  obtain ⟨W,hw,ht,hg⟩ := h.supporting
  exact ⟨hf,W,hw,ht,by rw [← plane_eval,← he,plane_eval,hg]⟩

theorem Contact.local_move (h : Contact x y) (ha : A ∈ unitaryGroup _ ℂ)
    (hb : B ∈ unitaryGroup _ ℂ) : Contact ((A ⊗ₖ B) *ᵥ x) ((A ⊗ₖ B) *ᵥ y) := by
  let U := A ⊗ₖ B
  have hu : U ∈ unitaryGroup _ ℂ := Schmidt.tensor_unit ha hb
  obtain ⟨W,hw,ht,hg⟩ := h.supporting
  refine ⟨⟨(move_inner hu x x).trans h.frame.le,(move_inner hu y y).trans h.frame.ri,
    (move_inner hu x y).trans h.frame.lr,(move_inner hu y x).trans h.frame.rl⟩,
    U*W*star U,Schmidt.rotated_bp A B hw,?_,?_⟩
  · rw [trace_mul_cycle,mem_unitaryGroup_iff'.mp hu,one_mul,ht]
  · have eq := Schmidt.rotate_pair hu W (proj x+proj y)
    rw [Matrix.mul_add U,Matrix.add_mul,proj_conj,proj_conj] at eq
    rw [← plane_eval,eq,plane_eval,hg]

theorem adj_unit (ha : A ∈ unitaryGroup _ ℂ) : star A ∈ unitaryGroup _ ℂ := by
  rw [mem_unitaryGroup_iff,star_star]
  exact mem_unitaryGroup_iff'.mp ha

theorem undo (ha : A ∈ unitaryGroup _ ℂ) (hb : B ∈ unitaryGroup _ ℂ)
    (h : Canonical ((A ⊗ₖ B) *ᵥ x) ((A ⊗ₖ B) *ᵥ y)) : Canonical x y := by
  obtain ⟨C,D,hc,hd,he⟩ := h
  have hu := mem_unitaryGroup_iff'.mp (Schmidt.tensor_unit ha hb)
  refine ⟨star A*C,star B*D,Submonoid.mul_mem _ (adj_unit ha) hc,
    Submonoid.mul_mem _ (adj_unit hb) hd,?_⟩
  have hs : star A ⊗ₖ star B = star (A ⊗ₖ B) := by
    change Aᴴ ⊗ₖ Bᴴ = (A ⊗ₖ B)ᴴ
    rw [conjTranspose_kronecker]
  rw [← proj_conj,← proj_conj,← Matrix.add_mul,← Matrix.mul_add] at he
  rw [mul_kronecker_mul,hs,star_mul,star_star,Matrix.mul_assoc,Matrix.mul_assoc,
    ← Matrix.mul_assoc (C ⊗ₖ D),← Matrix.mul_assoc _ (star (C ⊗ₖ D)),← he]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,one_mul,
    Matrix.mul_assoc,hu,mul_one]

def Edge (y : V) : Prop := ∀ j, y (2,j) = 0 ∧ y (j,2) = 0
def Aligned (x y : V) : Prop := Edge y ∧ x (2,1) = 0 ∧ x (1,2) = 0

def Half (x : V) : Prop := ‖x (0,2)‖^2=1/2 ∧ ‖x (2,0)‖^2=1/2

def AlignedDrop : Prop := ∀ x y, Contact x y → Aligned x y → Half x

theorem unit_sum (h : star x ⬝ᵥ x = 1) :
    ‖x (0,0)‖^2 + ‖x (0,1)‖^2 + ‖x (0,2)‖^2 +
    ‖x (1,0)‖^2 + ‖x (1,1)‖^2 + ‖x (1,2)‖^2 +
    ‖x (2,0)‖^2 + ‖x (2,1)‖^2 + ‖x (2,2)‖^2 = 1 := by
  rw [mass] at h
  have hh : ∑ i, ‖x i‖ ^ 2 = 1 := by exact_mod_cast h
  simp [Fintype.sum_prod_type,Fin.sum_univ_succ] at hh
  linarith only [hh]

theorem Half.support (h : Half x) (hu : star x ⬝ᵥ x = 1) :
    ∀ i j, (i,j) ≠ (0,2) → (i,j) ≠ (2,0) → x (i,j) = 0 := by
  rw [mass] at hu
  have hh : ∑ i, ‖x i‖ ^ 2 = 1 := by exact_mod_cast hu
  let S : Finset (Fin 3 × Fin 3) := Finset.univ.erase (0,2)
  have he : ‖x (0,2)‖^2 + ∑ i ∈ S, ‖x i‖^2 = 1 :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ _)).trans hh
  have he' := Finset.add_sum_erase S (fun i => ‖x i‖^2) (show (2,0) ∈ S by simp [S])
  have hz : ∑ i ∈ S.erase (2,0), ‖x i‖^2 = 0 := by linarith only [he,he',h.1,h.2]
  intro i j h₁ h₂
  have hn := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz
    (i,j) (Finset.mem_erase.mpr ⟨h₂,Finset.mem_erase.mpr ⟨h₁,Finset.mem_univ _⟩⟩)
  simpa using hn

end RankTwo
end OpenQuantumProblem15
