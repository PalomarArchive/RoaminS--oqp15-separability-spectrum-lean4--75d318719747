module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.RankTwoAxes
public import OQP15.RankTwoPencil

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace RankTwo
open PurityContact _root_.OpenQuantumProblem15.Maximal OrbitVariation Schmidt
open GurvitsBarnum.Contr

def Fixes (A : Factor) := ∀ j, A 2 j = if j=2 then 1 else 0

theorem point_axis (z : Fin 3 → ℂ) :
    ∃ A : Factor, A ∈ unitaryGroup _ ℂ ∧ Fixes A ∧ (A *ᵥ z) 1 = 0 := by
  let v : Fin 3 → ℂ := ![z 0,z 1,0]
  let w : Fin 3 → ℂ := ![(vn v:ℂ),0,0]
  let e : Fin 3 → ℂ := ![0,0,1]
  have h : star v ⬝ᵥ v = star w ⬝ᵥ w := by
    rw [star_dot_self_eq]
    simp [w,dotProduct,Fin.sum_univ_succ,sq]
  obtain ⟨A,ha,he,hf⟩ := align h
  have hh := hf e (by simp [e,v,dotProduct,Fin.sum_univ_succ])
    (by simp [e,w,dotProduct,Fin.sum_univ_succ])
  have hg : star A *ᵥ e = e := by
    conv_lhs => rhs; rw [← hh]
    rw [mulVec_mulVec,mem_unitaryGroup_iff'.mp ha,one_mulVec]
  refine ⟨A,ha,fun j => ?_,?_⟩
  · have eq := congrArg star (congrFun hg j)
    fin_cases j <;> simpa [e,mulVec,dotProduct,Matrix.star_apply,Fin.sum_univ_succ] using eq
  · have hz : z = v + z 2 • e := by funext i; fin_cases i <;> simp [v,e]
    rw [hz]
    rw [mulVec_add,Matrix.mulVec_smul,he,hh]
    simp [w,e]

theorem edge_action {A B : Factor} (ha : Fixes A) (hb : Fixes B)
    (x : V) (i : Fin 3) :
    ((A ⊗ₖ B) *ᵥ x) (2,i) = (B *ᵥ (fun j => x (2,j))) i ∧
    ((A ⊗ₖ B) *ᵥ x) (i,2) = (A *ᵥ (fun j => x (j,2))) i := by
  unfold Fixes at ha hb
  simp [mulVec,dotProduct,Fintype.sum_prod_type,kroneckerMap_apply,ha,hb,ite_mul,mul_ite]

theorem make_aligned {x y : V} (he : Edge y) :
    ∃ A B : Factor, A ∈ unitaryGroup _ ℂ ∧ B ∈ unitaryGroup _ ℂ ∧
      Aligned ((A ⊗ₖ B) *ᵥ x) ((A ⊗ₖ B) *ᵥ y) := by
  obtain ⟨A,ha,hA,hl⟩ := point_axis (fun j => x (j,2))
  obtain ⟨B,hb,hB,hr⟩ := point_axis (fun j => x (2,j))
  refine ⟨A,B,ha,hb,fun j => ?_,(edge_action hA hB x 1).1.trans hr,
    (edge_action hA hB x 1).2.trans hl⟩
  obtain ⟨h₁,h₂⟩ := edge_action hA hB y j
  rw [h₁,h₂,show (fun i => y (2,i)) = 0 from funext fun i => (he i).1,
    show (fun i => y (i,2)) = 0 from funext fun i => (he i).2,mulVec_zero,mulVec_zero]
  exact ⟨rfl,rfl⟩

theorem equal_of_drop (hd : AlignedDrop) : EqualityPlanes := by
  intro W hw ht x y hf he
  obtain ⟨u,v,h,hh,hs⟩ := singular_member (x:=x) (y:=y) ⟨hf,W,hw,ht,he⟩
  obtain ⟨A,B,ha,hb,hedge⟩ := both_edges hs
  obtain ⟨C,D,hc,hd',hal⟩ := make_aligned (x:=(A ⊗ₖ B) *ᵥ u) hedge
  have hp := aligned_canonical hd ((h.local_move ha hb).local_move hc hd') hal
  obtain ⟨L,R,hl,hr,hg⟩ := undo ha hb (undo hc hd' hp)
  exact ⟨L,R,hl,hr,hh.trans hg⟩

end RankTwo
end OpenQuantumProblem15
