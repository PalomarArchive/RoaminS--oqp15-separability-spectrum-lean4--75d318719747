module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleSpoke

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

open GurvitsBarnum.Contr
variable {n m : ℕ} {W : State n m} {u v w : Fin m → ℂ}

theorem attain_side (hv : star u ⬝ᵥ v = 0) (hw' : star w ⬝ᵥ w = 1)
    (hw : star u ⬝ᵥ w = 0) :
    ∃ a : Fin m → ℂ, star a ⬝ᵥ a = 1 ∧ star u ⬝ᵥ a = 0 ∧ star a ⬝ᵥ v = (vn v:ℂ) := by
  by_cases hz : v = 0
  · exact ⟨_,hw',hw,by simp [hz,vn]⟩
  have hn : vn v ≠ 0 := by unfold vn; simpa using hz
  refine ⟨(vn v:ℂ)⁻¹ • v,?_,?_,?_⟩
  · rw [star_dot_self_eq,vn_smul]
    simp [Real.norm_of_nonneg (vn_nonneg _),hn]
  · rw [dotProduct_smul,hv,smul_zero]
  · rw [star_smul,smul_dotProduct,star_dot_self_eq,smul_eq_mul,star_inv₀,
      Complex.star_def,Complex.conj_ofReal,Complex.ofReal_pow]
    have hn' := Complex.ofReal_ne_zero.mpr hn
    field_simp

theorem corners (hm : 0 < m) (hw : IsProductPositive W) {i j : Fin n} (hne : i ≠ j)
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) (ho : star u ⬝ᵥ v = 0)
    (hz : star u ⬝ᵥ piece W i j *ᵥ u = 0) :
    (vn (piece W i j *ᵥ u) + vn ((piece W i j)ᴴ *ᵥ u))^2 ≤ blockTr W i * blockTr W j := by
  have hz' : star u ⬝ᵥ (piece W i j)ᴴ *ᵥ u = 0 := by
    rw [dotProduct_mulVec,← star_mulVec,Schmidt.flip,hz,star_zero]
  obtain ⟨a,ha,ha',ha''⟩ := attain_side hz' hv ho
  obtain ⟨b,hb,hb',hb''⟩ := attain_side hz hv ho
  have hh := choi_pair hm hw (fork_bdd hu ha hb ha' hb') hne
  rw [fork,mul_add,trace_add,mul_vecMulVec,mul_vecMulVec,trace_vecMulVec,trace_vecMulVec,
    dotProduct_comm,dotProduct_comm (piece W i j *ᵥ u),hb'',show star u ⬝ᵥ piece W i j *ᵥ a = star ((piece W i j)ᴴ *ᵥ u) ⬝ᵥ a by
      rw [star_mulVec,conjTranspose_conjTranspose,dotProduct_mulVec],
    Schmidt.flip (x:=(piece W i j)ᴴ *ᵥ u),ha''] at hh
  simpa [add_comm] using hh

end Triangle

end OpenQuantumProblem15
