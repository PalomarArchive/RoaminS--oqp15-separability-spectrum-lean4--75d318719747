module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.RankTwoSpectral
public import OQP15.SchmidtGap
public import OQP15.PPTBoundary

@[expose] public section

/- OQP15.RankTwoRelative -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace RankTwo
open PurityContact _root_.OpenQuantumProblem15.Maximal OrbitVariation

def Classification : Prop :=
  ∀ W : Mat, IsProductPositive W → W.trace = 1 → ∀ x y : V, Frame x y →
    (form W x).re+(form W y).re = -(Real.sqrt 2)⁻¹ →
    ∃ v : V, v ≠ 0 ∧ W = partialTranspose (proj v)

theorem endpoint_regular {x y : V} (hf : Frame x y) :
    (state (proj x + proj y) (Real.sqrt 2)).det ≠ 0 := by
  obtain ⟨hh,hs,_⟩ := plane_projection hf
  have hp := (density hh hs (plane_projection hf).2.2 (by positivity : 0 ≤ Real.sqrt 2)).1
  apply hp.posDef_iff_det_ne_zero.mp
  have hv : 0 < (9+2*Real.sqrt 2)⁻¹ := by positivity
  exact (PosDef.one.add_posSemidef ((projection_pos hh hs).smul
    (show (0:ℂ) ≤ (Real.sqrt 2:ℂ) by exact_mod_cast Real.sqrt_nonneg _))).smul
    (show (0:ℂ) < ((9+2*Real.sqrt 2:ℝ):ℂ)⁻¹ by exact_mod_cast hv)

theorem contact_forces_singular (hc : Classification) (hb : Bound)
    {x y : V} (hf : Frame x y) {W : Mat} (hw : IsProductPositive W)
    (ht : W.trace = 1) (hs : IsPPT (state (proj x + proj y) (Real.sqrt 2)))
    (hg : (W * state (proj x + proj y) (Real.sqrt 2)).trace.re ≤ 0) :
    (partialTranspose (state (proj x + proj y) (Real.sqrt 2))).det = 0 := by
  have e : (form W x).re+(form W y).re = -(Real.sqrt 2)⁻¹ := by
    have hu : 0 < Real.sqrt 2 := by positivity
    have h := hg
    rw [expectation W ht] at h
    have h' := nonpos_of_mul_nonpos_right h (by positivity : 0 < (9+2*Real.sqrt 2)⁻¹)
    refine le_antisymm ?_ (hb W hw ht x y hf)
    apply le_of_mul_le_mul_left _ hu
    rw [mul_neg,mul_inv_cancel₀ hu.ne']
    linarith
  obtain ⟨v,hv,rfl⟩ := hc W hw ht x y hf e
  rw [← pt_trace_pair,pt_invol,trace_mul_comm,show proj v = vecMulVec v (star v) by rfl,mul_vecMulVec,trace_vecMulVec,
    dotProduct_comm] at hg
  have hn := Complex.nonneg_iff.mp (hs.dotProduct_mulVec_nonneg v)
  exact exists_mulVec_eq_zero_iff.mp ⟨v,hv,hs.dotProduct_mulVec_zero_iff.mp
    (Complex.ext (le_antisymm hg hn.1) hn.2.symm)⟩

theorem relative_plane (hc : Classification) (hb : Bound) {x y : V} (hf : Frame x y)
    (X : Density) (he : X.val = state (proj x + proj y) (Real.sqrt 2)) : Rel X := by
  have ha : IsAbsolutelyPPT X.val := by
    rw [he]
    obtain ⟨hh,hs,ht⟩ := plane_projection hf
    exact (absolute_of_bound hb _ hh hs ht _ (Real.sqrt_nonneg _) le_rfl).appt
  have hx : X.val ∉ closure (pptBad 3 3) := by
    intro hp
    obtain ⟨W,hw,ht,hg,_⟩ := ppt_witness (by decide) (by decide) hp
    have hs : IsPPT X.val := by simpa using ha 1 (Submonoid.one_mem _)
    have hz : (partialTranspose X.val).det = 0 := by
      rw [he] at hs hg ⊢
      exact contact_forces_singular hc hb hf hw (full_trace hw.1 ht) hs hg
    obtain ⟨v,hv⟩ := boundary_of_zero hp X.property ha (by rw [he]; exact endpoint_regular hf) hz
    exact Schmidt.ordered_exclusion (by decide) le_rfl hv
  refine interior_maximal (t:=(Subtype.val : Density → Mat) ⁻¹' (closure (pptBad 3 3))ᶜ) ?_
    (isClosed_closure.isOpen_compl.preimage continuous_subtype_val) hx
  intro Y hy hP
  by_contra hn
  exact hy (subset_closure (show Y.val ∈ pptBad 3 3 from ⟨Y.property,hP,hn⟩))

theorem spectral_plane (hc : Classification) (hb : Bound) {x y : V} (hf : Frame x y) :
    Spectral (state (proj x + proj y) (Real.sqrt 2)) := by
  obtain ⟨hh,hs,ht⟩ := plane_projection hf
  apply spectral_of_relative ⟨_,density hh hs ht (Real.sqrt_nonneg _)⟩
  intro U hU
  have hf' : Frame (U *ᵥ x) (U *ᵥ y) :=
    ⟨(move_inner hU _ _).trans hf.le,(move_inner hU _ _).trans hf.ri,
      (move_inner hU _ _).trans hf.lr,(move_inner hU _ _).trans hf.rl⟩
  apply relative_plane hc hb hf'
  simp only [state,Matrix.mul_smul,Matrix.smul_mul,mul_add,add_mul,mul_one,
    mem_unitaryGroup_iff.mp hU,proj_conj]

end RankTwo
end OpenQuantumProblem15

end

/- OQP15.RankTwoCritical -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace RankTwo
open PurityContact _root_.OpenQuantumProblem15.Maximal OrbitVariation

theorem standard_frame : Frame canonicalVec1 canonicalVec2 := by
  have he : (((Real.sqrt 2)⁻¹:ℝ):ℂ)*(((Real.sqrt 2)⁻¹:ℝ):ℂ) = 1/2 := by
    rw [← sq,← Complex.ofReal_pow,inv_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  rw [Complex.ofReal_inv] at he
  constructor <;> norm_num [canonicalVec1,canonicalVec2,dotProduct,Fintype.sum_prod_type,
    Fin.sum_univ_succ,Complex.star_def,he]

theorem critical_of_classification (hc : Classification) (hb : Bound) :
    let Pcan : Mat := rankOne canonicalVec1 + rankOne canonicalVec2
    let ρ₀ : Mat := (((9 + 2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹) • (1 + (Real.sqrt 2 : ℂ) • Pcan)
    ∃ δ : ℝ, 0 < δ ∧ ∀ (ρ : Mat), IsDensityMatrix ρ → IsAbsolutelyPPT ρ →
      (∃ U ∈ Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ,
        ((U * ρ * star U - ρ₀) * (U * ρ * star U - ρ₀)).trace.re < δ ^ 2) →
      IsAbsolutelySeparable ρ :=
  spectral_plane hc hb standard_frame

end RankTwo
end OpenQuantumProblem15

end
