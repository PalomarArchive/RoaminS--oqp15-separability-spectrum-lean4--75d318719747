module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.OrbitMatched

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitWeight
open RankTwo

theorem solve {A : Factor} {x y : R3} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (ha : A.PosDef) (hh : (A-((q/p:ℝ):ℂ) • P x).PosDef) :
    let b := (star x ⬝ᵥ A⁻¹ *ᵥ y) / ((p/q - (star x ⬝ᵥ A⁻¹ *ᵥ x).re:ℝ):ℂ)
    ∃ v : R3, (A-((q/p:ℝ):ℂ) • P x) *ᵥ v=y ∧ star x ⬝ᵥ v = ((p/q:ℝ):ℂ)*b := by
  let r := p/q
  let t := star x ⬝ᵥ A⁻¹ *ᵥ x
  let b := (star x ⬝ᵥ A⁻¹ *ᵥ y) / ((r-t.re:ℝ):ℂ)
  let v := A⁻¹ *ᵥ (y+b • x)
  have he : A*A⁻¹=1 := Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (ha.posSemidef.posDef_iff_det_ne_zero.mp ha))
  have hi : t=((t.re:ℝ):ℂ) := by
    have hg : star x ⬝ᵥ A⁻¹ *ᵥ x = star (A⁻¹ *ᵥ x) ⬝ᵥ A *ᵥ (A⁻¹ *ᵥ x) := by
      conv_lhs => lhs; rw [← one_mulVec x,← he,← mulVec_mulVec]
      rw [star_mulVec,ha.isHermitian.eq,← dotProduct_mulVec]
    refine Complex.ext rfl ?_
    rw [Complex.ofReal_im,show t=_ from hg]
    exact ha.isHermitian.im_star_dotProduct_mulVec_self _
  have hn : (↑(r-t.re):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (sub_pos.mpr (inverse_gap hp hq ha hh)).ne'
  have hz : b*((r-t.re:ℝ):ℂ) = star x ⬝ᵥ A⁻¹ *ᵥ y := div_mul_cancel₀ _ hn
  have hx : star x ⬝ᵥ v=(r:ℂ)*b := by
    unfold v
    rw [mulVec_add,Matrix.mulVec_smul,dotProduct_add,dotProduct_smul,
      smul_eq_mul,← hz,Complex.ofReal_sub,← hi]
    change b*((r:ℂ)-t)+b*t=_
    ring
  refine ⟨v,?_,hx⟩
  have hv : A *ᵥ v=y+b • x := by unfold v; rw [mulVec_mulVec,he,one_mulVec]
  have hr : ((q/p:ℝ):ℂ)*(r:ℂ)=1 := by
    rw [← Complex.ofReal_mul]
    unfold r
    rw [show q/p*(p/q)=1 by field_simp,Complex.ofReal_one]
  rw [sub_mulVec,hv,smul_mulVec,P_act,hx,smul_smul,← mul_assoc,hr,one_mul,add_sub_cancel_right]

end OrbitWeight
end OpenQuantumProblem15
