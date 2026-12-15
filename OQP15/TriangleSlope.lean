module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleDirectional

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr

theorem adverse (hx : Side x) : ∃ a : V, Side a ∧ star a ⬝ᵥ a = 1 ∧
    (star a ⬝ᵥ x).re = -vn x := by
  by_cases hz : x=0
  · exact ⟨e 1,by simp [e,axis,Side],axis_unit _,by simp [hz,vn]⟩
  have hn : vn x ≠ 0 := by unfold vn; simpa using hz
  let c := -((vn x:ℂ)⁻¹)
  refine ⟨c • x,?_,?_,?_⟩
  · rw [Side,Pi.smul_apply,hx,smul_zero]
  · rw [star_dot_self_eq,vn_smul]
    simp [c,Real.norm_of_nonneg (vn_nonneg _),hn]
  rw [star_smul,smul_dotProduct,star_dot_self_eq,smul_eq_mul]
  have he : star c * ((vn x ^ 2:ℝ):ℂ) = - (vn x:ℂ) := by
    simp only [c,star_neg,star_inv₀,real_star,Complex.ofReal_pow]
    have hn' := Complex.ofReal_ne_zero.mpr hn
    field_simp
  rw [he,Complex.neg_re,Complex.ofReal_re]

theorem slope_pos : 0 < slopeR := by unfold slopeR; positivity
theorem slope_sq : (4*slopeR)^2 = 8/3 := by
  rw [mul_pow,slopeR,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 24)]
  norm_num

theorem slope_bound (hw : IsProductPositive W) (ht : Top W) (hu : Side u) :
    4*slopeR*peak W*vn (sideVec W u u) ≤ N W u := by
  obtain ⟨x,hx,hx',he⟩ := adverse (sideVec_side W u u)
  have hh := direction hw ht hu hx hx'
  rw [← side_pair W u u hx,he] at hh
  linarith

theorem peak_nonneg (hw : IsProductPositive W) : 0 ≤ peak W := by
  rw [peak,← product_entry W 0 0 0 0]
  exact hw.2 _ _

theorem N_nonneg (hw : IsProductPositive W) (ht : Top W) (hu : Side u) :
    0 ≤ N W u :=
  (mul_nonneg (mul_nonneg (by have := slope_pos; positivity) (peak_nonneg hw))
    (vn_nonneg _)).trans (slope_bound hw ht hu)

theorem slope_energy (hw : IsProductPositive W) (ht : Top W) (hu : Side u) :
    (peak W)^2*vn (sideVec W u u)^2 ≤ 3/8*(N W u)^2 := by
  have hh := pow_le_pow_left₀ (mul_nonneg
    (mul_nonneg (by have := slope_pos; positivity) (peak_nonneg hw))
    (vn_nonneg _)) (slope_bound hw ht hu) 2
  rw [mul_pow,mul_pow,slope_sq] at hh
  linarith

end Triangle

end OpenQuantumProblem15
