module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.RankTwoContact
public import OQP15.NormalEigen

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace RankTwo
open PurityContact _root_.OpenQuantumProblem15.Maximal OrbitVariation Schmidt
variable {x y : V}

theorem mix (h : Contact x y) (t : ℂ) :
    ∃ (u v : V) (c : ℝ), Contact u v ∧ proj x+proj y=proj u+proj v ∧
    v = (c:ℂ) • (x-t • y) := by
  have hf := h.frame
  have hn : x-t • y ≠ 0 := by
    intro hz
    have hh := congrArg (fun z => star x ⬝ᵥ z) hz
    simp [dotProduct_sub,dotProduct_smul,hf.le,hf.lr] at hh
  obtain ⟨c,hc⟩ := normalize hn
  have hc' : (c:ℂ)^2*(1+t*star t) = 1 := by
    rw [star_smul,star_trivial,smul_dotProduct,dotProduct_smul,
      Complex.real_smul,Complex.real_smul,star_sub,star_smul,sub_dotProduct,
      dotProduct_sub,smul_dotProduct,dotProduct_sub,dotProduct_smul,dotProduct_smul,
      hf.le,hf.ri,hf.lr,hf.rl,smul_eq_mul,smul_eq_mul,smul_eq_mul] at hc
    linear_combination hc
  let u := (c:ℂ) • (star t • x+y)
  let v := (c:ℂ) • (x-t • y)
  have he : proj x + proj y = proj u + proj v := by
    ext i j : 2
    simp only [u,v,proj,Matrix.add_apply,vecMulVec_apply,Pi.star_apply,Pi.add_apply,
      Pi.sub_apply,Pi.smul_apply,smul_eq_mul,star_add,star_sub,star_mul,star_star,
      show star (c:ℂ) = (c:ℂ) by simp]
    linear_combination -(x i*star (x j)+y i*star (y j))*hc'
  have hg : Frame u v := by
    constructor <;> simp only [u,v,star_smul,star_sub,star_add,star_star,
      show star (c:ℂ) = (c:ℂ) by simp,smul_dotProduct,dotProduct_smul,add_dotProduct,
      sub_dotProduct,dotProduct_add,dotProduct_sub,hf.le,hf.ri,hf.lr,hf.rl,smul_eq_mul] <;>
      first | ring1 | linear_combination hc'
  exact ⟨u,v,c,h.change hg he,he,rfl⟩

theorem singular_member (h : Contact x y) :
    ∃ u v, Contact u v ∧ proj x+proj y=proj u+proj v ∧ (mat v).det=0 := by
  by_cases hd : (mat y).det = 0
  · exact ⟨x,y,h,rfl,hd⟩
  let T := (mat y)⁻¹ * mat x
  obtain ⟨t,ht⟩ := Module.End.exists_eigenvalue T.mulVecLin
  obtain ⟨z,hz⟩ := ht.exists_hasEigenvector
  have he : T *ᵥ z = t • z := hz.apply_eq_smul
  have hi : mat y*T=mat x := by
    unfold T
    rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),one_mul]
  have hk : mat x *ᵥ z = t • (mat y *ᵥ z) := by
    rw [← hi,← mulVec_mulVec,he,Matrix.mulVec_smul]
  obtain ⟨u,v,c,hh,hh',hv⟩ := mix h t
  refine ⟨u,v,hh,hh',exists_mulVec_eq_zero_iff.mp ⟨z,hz.2,?_⟩⟩
  rw [hv,show mat ((c:ℂ) • (x-t • y)) = (c:ℂ) • (mat x-t • mat y) by rfl,
    smul_mulVec,sub_mulVec,smul_mulVec,hk,sub_self,smul_zero]

theorem null_row {M : Factor} (hd : M.det=0) :
    ∃ A : Factor, A ∈ unitaryGroup _ ℂ ∧ ∀ j, (A*M) 2 j = 0 := by
  obtain ⟨z,hz,hk⟩ := exists_mulVec_eq_zero_iff.mpr (show Mᵀ.det=0 by rw [det_transpose,hd])
  obtain ⟨c,_,hu⟩ := normalize_factor hz
  obtain ⟨U,hU,he⟩ := Compress.column 2 (c • z) hu
  have ha := adj_unit (conjB_unit hU)
  refine ⟨star (conjB U),ha,fun j => ?_⟩
  have hh : Mᵀ *ᵥ (c • z) = 0 := by rw [Matrix.mulVec_smul,hk,smul_zero]
  simpa [Matrix.mul_apply,Matrix.star_apply,conjB,conjTranspose_apply,he,mulVec,dotProduct,
    mul_comm] using congrFun hh j

theorem both_edges (hd : (mat y).det = 0) :
    ∃ A B : Factor, A ∈ unitaryGroup _ ℂ ∧ B ∈ unitaryGroup _ ℂ ∧ Edge ((A ⊗ₖ B) *ᵥ y) := by
  obtain ⟨A,ha,hl⟩ := null_row hd
  obtain ⟨B,hb,hr⟩ := null_row (show (mat y)ᵀ.det=0 by rw [det_transpose,hd])
  refine ⟨A,B,ha,hb,fun j => ?_⟩
  change mat ((A ⊗ₖ B) *ᵥ y) 2 j = 0 ∧ mat ((A ⊗ₖ B) *ᵥ y) j 2 = 0
  rw [mat_action]
  constructor
  · rw [Matrix.mul_apply]
    simp [hl]
  · have hh : mat y * Bᵀ = (B*(mat y)ᵀ)ᵀ := by rw [transpose_mul,transpose_transpose]
    rw [Matrix.mul_assoc,hh]
    rw [Matrix.mul_apply]
    simp [hr]

end RankTwo
end OpenQuantumProblem15
