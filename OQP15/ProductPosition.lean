module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.ProductMaximum

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Maximal
open PurityContact Compress
variable {n m : ℕ}

theorem unitary_move {U : Matrix (Fin n) (Fin n) ℂ} (hu : U ∈ unitaryGroup _ ℂ)
    {x} (hx : star x ⬝ᵥ x = 1) : star (U *ᵥ x) ⬝ᵥ (U *ᵥ x) = 1 := by
  rw [GurvitsBarnum.Contr.quad_conjTranspose_mul,show Uᴴ * U = 1 from mem_unitaryGroup_iff'.mp hu,one_mulVec,hx]

theorem pick {W : State n m} (hw : IsProductPositive W) (i : Fin n) (j : Fin m) :
    ∃ T ∈ unitaryGroup (Fin n × Fin m) ℂ, IsProductPositive (T*W*star T) ∧
      Peaked (T*W*star T) i j := by
  obtain ⟨a,b,ha,hb,h⟩ := maximum W i j
  obtain ⟨U,hu,hc⟩ := column i a ha
  obtain ⟨V,hv,hd⟩ := column j b hb
  let T := U ⊗ₖ V
  have ht : Tᴴ ∈ unitaryGroup _ ℂ := by
    rw [mem_unitaryGroup_iff]
    change Tᴴ * (Tᴴ)ᴴ = 1
    have hu' : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hu
    have hv' : Vᴴ * V = 1 := mem_unitaryGroup_iff'.mp hv
    rw [conjTranspose_conjTranspose]
    unfold T
    rw [conjTranspose_kronecker,← mul_kronecker_mul,hu',hv',one_kronecker_one]
  refine ⟨Tᴴ,ht,?_⟩
  have he : star Tᴴ = T := conjTranspose_conjTranspose _
  rw [he]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      hw.1.eq,Matrix.mul_assoc]
  · intro x y
    change 0 ≤ (L (Tᴴ * W * T) x y x y).re
    unfold T
    rw [moved_L]
    exact hw.2 _ _
  · intro x y hx hy
    have ea : U *ᵥ axis i = a := by
      ext k
      simp [axis,mulVec,dotProduct,Pi.single_apply,mul_ite,hc]
    have eb : V *ᵥ axis j = b := by
      ext k
      simp [axis,mulVec,dotProduct,Pi.single_apply,mul_ite,hd]
    unfold T
    rw [← entry ((U ⊗ₖ V)ᴴ * W * (U ⊗ₖ V)) i j i j,moved_L,moved_L,ea,eb]
    exact h _ _ (unitary_move hu hx) (unitary_move hv hy)

def positioned (i : Fin n) (j : Fin m) :=
  bad n m ∩ {p | Peaked p.2 i j}

theorem position_bad (i : Fin n) (j : Fin m) {R W : State n m}
    (h : (R,W) ∈ bad n m) :
    ∃ p ∈ positioned i j, (p.1 * p.1).trace.re = (R*R).trace.re := by
  obtain ⟨hr,ha,hw,ht,hg⟩ := h
  obtain ⟨T,hT,hB,hP⟩ := pick hw i j
  refine ⟨(T*R*star T,T*W*star T),⟨⟨Bridge.isDensityMatrix_conj hr hT,rotation ha hT,hB,
    ?_,?_⟩,hP⟩,congrArg Complex.re (Bridge.trace_conj_mul_conj hT)⟩
  · change (T*W*star T).trace.re = 1
    rw [trace_mul_cycle,mem_unitaryGroup_iff'.mp hT,Matrix.one_mul]
    exact ht
  · have he : T*W*star T*(T*R*star T) = T*(W*R)*star T := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star T) T,mem_unitaryGroup_iff'.mp hT,one_mul]
    change (T*W*star T*(T*R*star T)).trace.re < 0
    rw [he,trace_mul_cycle,mem_unitaryGroup_iff'.mp hT,one_mul]
    exact hg

end Maximal
end OpenQuantumProblem15
