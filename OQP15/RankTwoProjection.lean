module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.OrbitFrame

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace RankTwo
open PurityContact _root_.OpenQuantumProblem15.Maximal OrbitVariation

abbrev Mat := State 3 3
abbrev V := Vec 3 3

theorem projection_pos {P : Mat} (h : P.IsHermitian) (hs : P*P=P) : P.PosSemidef := by
  simpa only [h.eq,hs] using posSemidef_self_mul_conjTranspose P

theorem projection_step {P : Mat} (h : P.IsHermitian) (hs : P*P=P) (ht : P.trace ≠ 0) :
    ∃ x : V, star x ⬝ᵥ x = 1 ∧ P *ᵥ x = x ∧ (P-proj x).IsHermitian ∧
      (P-proj x)*(P-proj x)=P-proj x ∧ (P-proj x).trace = P.trace-1 ∧
      (P-proj x) *ᵥ x = 0 := by
  have hn : ∃ j, (fun i => P i j) ≠ 0 := by
    by_contra! hh
    exact ht (by rw [show P = 0 by ext i j : 2; exact congrFun (hh j) i,trace_zero])
  obtain ⟨j,hj⟩ := hn
  let v : V := fun i => P i j
  have hv : P *ᵥ v = v := by
    funext i
    exact congrArg (fun A : Mat => A i j) hs
  obtain ⟨c,hc⟩ := normalize (v:=v) hj
  let x := c • v
  have hx : P *ᵥ x = x := by rw [show x = c • v by rfl,Matrix.mulVec_smul,hv]
  have hl : P * proj x = proj x := by rw [proj,mul_vecMulVec,hx]
  have hr := congrArg conjTranspose hl
  rw [conjTranspose_mul,h.eq,(proj_hermitian x).eq] at hr
  have hh : proj x *ᵥ x = x := by
    rw [proj,dyad_vec,show star x ⬝ᵥ x = 1 from hc,one_smul]
  have hsq : proj x * proj x = proj x := by
    conv_lhs => rhs; unfold proj
    rw [mul_vecMulVec,hh]
    rfl
  refine ⟨x,hc,hx,h.sub (proj_hermitian _),?_,?_,?_⟩
  · rw [sub_mul,mul_sub,mul_sub,hs,hl,hr,hsq,sub_self,sub_zero]
  · rw [trace_sub,proj,trace_vecMulVec,dotProduct_comm,show star x ⬝ᵥ x = 1 from hc]
  · rw [sub_mulVec,hx,hh,sub_self]

theorem split_projection {P : Mat} (h : P.IsHermitian) (hs : P*P=P) (ht : P.trace=2) :
    ∃ x y : V, Frame x y ∧ P = proj x + proj y := by
  obtain ⟨x,hx,_,hh,hs',ht',hz⟩ := projection_step h hs (by rw [ht]; norm_num)
  rw [ht,show (2:ℂ)-1=1 by norm_num] at ht'
  obtain ⟨y,hy,he,hq,hq',hu,_⟩ := projection_step hh hs' (by rw [ht']; norm_num)
  have heq : P-proj x = proj y := sub_eq_zero.mp
    ((projection_pos hq hq').trace_eq_zero_iff.mp (by rw [hu,ht',sub_self]))
  have hxy : star x ⬝ᵥ y = 0 := by
    calc
      _ = star x ⬝ᵥ (P-proj x) *ᵥ y := by rw [he]
      _ = star ((P-proj x) *ᵥ x) ⬝ᵥ y := by
        rw [star_mulVec,hh.eq,← dotProduct_mulVec]
      _ = 0 := by rw [hz,star_zero,zero_dotProduct]
  exact ⟨x,y,⟨hx,hy,hxy,by rw [Kondra.dot_flip,hxy,star_zero]⟩,
    by rw [← heq]; abel⟩

theorem plane_projection {x y : V} (h : Frame x y) :
    (proj x + proj y).IsHermitian ∧
    (proj x + proj y)*(proj x + proj y)=proj x + proj y ∧
    (proj x + proj y).trace=2 := by
  refine ⟨(proj_hermitian _).add (proj_hermitian _),?_,?_⟩
  · change (dy x x + dy y y)*(dy x x + dy y y) = dy x x + dy y y
    simp only [add_mul,mul_add,dy_mul,h.le,h.ri,h.lr,h.rl,
      zero_smul,one_smul,zero_add,add_zero]
  · rw [trace_add,proj,proj,trace_vecMulVec,trace_vecMulVec,dotProduct_comm,
      h.le,dotProduct_comm,h.ri]
    norm_num

end RankTwo
end OpenQuantumProblem15
