module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.RankTwoCritical
public import OQP15.Rigidity
public import OQP15.SchmidtEntry

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace RankTwo
open PurityContact _root_.OpenQuantumProblem15.Maximal OrbitVariation

abbrev Factor := Matrix (Fin 3) (Fin 3) ℂ

def Canonical (x y : V) : Prop :=
  ∃ A B : Factor, A ∈ unitaryGroup _ ℂ ∧ B ∈ unitaryGroup _ ℂ ∧
    proj x + proj y = (A ⊗ₖ B) * (proj canonicalVec1+proj canonicalVec2) * star (A ⊗ₖ B)

theorem plane_eval (W : Mat) (x y : V) :
    (W*(proj x+proj y)).trace.re=(form W x).re+(form W y).re := by
  rw [mul_add,trace_add,Complex.add_re]
  have h (z : V) : (W*proj z).trace = form W z := by
    rw [proj,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
    rfl
  rw [h,h]

theorem canonical_witness {x y : V} (hc : Canonical x y) {W : Mat}
    (hw : IsProductPositive W) (ht : W.trace = 1)
    (he : (form W x).re+(form W y).re = -(Real.sqrt 2)⁻¹) :
    ∃ v : V, v ≠ 0 ∧ W = partialTranspose (proj v) := by
  obtain ⟨A,B,hA,hB,hp⟩ := hc
  let U := A ⊗ₖ B
  have hu : U ∈ unitaryGroup _ ℂ := Schmidt.tensor_unit hA hB
  have h1 := mem_unitaryGroup_iff.mp hu
  let T := star U * W * U
  have hT : IsProductPositive T := by
    change IsProductPositive ((A ⊗ₖ B)ᴴ * W * (A ⊗ₖ B))
    rw [conjTranspose_kronecker]
    simpa only [show star (Aᴴ ⊗ₖ Bᴴ) = A ⊗ₖ B by
      change (Aᴴ ⊗ₖ Bᴴ)ᴴ = _
      rw [conjTranspose_kronecker,conjTranspose_conjTranspose,conjTranspose_conjTranspose]]
      using Schmidt.rotated_bp Aᴴ Bᴴ hw
  have htr : T.trace = 1 := by rw [show T=star U*W*U by rfl,trace_mul_cycle,h1,one_mul,ht]
  have hrev : U*T*star U=W := by
    unfold T
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h1,one_mul,Matrix.mul_assoc,h1,mul_one]
  have eq := Schmidt.rotate_pair hu T (proj canonicalVec1+proj canonicalVec2)
  rw [hrev,← show proj x+proj y=U*(proj canonicalVec1+proj canonicalVec2)*star U from hp] at eq
  have hcan : T = canonicalSupportingWitness := by
    apply canonical_plane_unique_supporting_witness T hT htr
    change (form T canonicalVec1).re+(form T canonicalVec2).re = _
    rw [← plane_eval,← eq,plane_eval,he]
  let v := (A ⊗ₖ Schmidt.conjB B) *ᵥ canonicalWitnessVec
  have hW : W = partialTranspose (proj v) := by
    rw [← hrev,hcan]
    change (A ⊗ₖ B)*partialTranspose (proj canonicalWitnessVec)*star (A ⊗ₖ B) = _
    rw [← Schmidt.local_pt,proj_conj]
  refine ⟨v,fun hz => ?_,hW⟩
  have hzero : W=0 := by
    rw [hW,hz]
    ext i j : 2
    simp [partialTranspose,proj]
  rw [hzero,trace_zero] at ht
  exact zero_ne_one ht

def EqualityPlanes : Prop :=
  ∀ W : Mat, IsProductPositive W → W.trace = 1 → ∀ x y : V, Frame x y →
    (form W x).re+(form W y).re = -(Real.sqrt 2)⁻¹ → Canonical x y

theorem classified (hp : EqualityPlanes) : Classification := by
  intro W hw ht x y hf he
  exact canonical_witness (hp W hw ht x y hf he) hw ht he

end RankTwo
end OpenQuantumProblem15
