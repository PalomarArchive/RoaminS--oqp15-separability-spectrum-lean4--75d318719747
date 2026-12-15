module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleDeficit
public import OQP15.TriangleDerivative

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr

theorem max_axis (ht : Top W) (i : I) (x : V)
    (hu : star x ⬝ᵥ x = 1) : (bracket (piece W i i) x x).re ≤ peak W := by
  have he := ht (e i) x (axis_unit i) hu
  rw [← block_pair,axis_bracket,block] at he
  exact he

theorem axis_data (hw : IsProductPositive W) (ht : Top W) (i : I) :
    ∃ d : I → ℝ, (∀ j, 0 ≤ d j ∧ d j ≤ peak W) ∧
      blockTr W i = ∑ j, d j ∧ F2 (piece W i i) = ∑ j, d j^2 := by
  let A := piece W i i
  have hp := piece_pos hw i
  obtain ⟨U,d,hu,he⟩ := exists_cdiag_of_isHermitian hp.isHermitian
  have hU : U ∈ unitaryGroup _ ℂ := mem_unitaryGroup_iff'.mpr hu
  change A = U * diagonal (fun j => (d j:ℂ)) * star U at he
  have hh : Uᴴ*A*U = diagonal (fun j => (d j:ℂ)) := by
    rw [he,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,
      Matrix.mul_assoc,mem_unitaryGroup_iff'.mp hU,Matrix.mul_one]
  refine ⟨d,fun j => ?_,?_,?_⟩
  · have hv := hp.conjTranspose_mul_mul_same U
    change (Uᴴ*A*U).PosSemidef at hv
    rw [hh] at hv
    have hu' := (Schmidt.isometry hU (e j) (e j)).trans (axis_unit j)
    have ht' := max_axis ht i _ hu'
    change (bracket A (U *ᵥ e j) (U *ᵥ e j)).re ≤ _ at ht'
    rw [← move_bracket,hh,axis_bracket,diagonal_apply_eq,Complex.ofReal_re] at ht'
    exact ⟨by simpa using (Complex.nonneg_iff.mp (hv.diag_nonneg (i:=j))).1,ht'⟩
  · change A.trace.re = _
    rw [he,trace_mul_cycle,mem_unitaryGroup_iff'.mp hU,one_mul]
    simp [Complex.re_sum]
  · rw [← F2_trace,piece_star hw.1]
    change (A*A).trace.re = _
    rw [he,Bridge.trace_conj_mul_conj hU,diagonal_mul_diagonal,trace_diagonal]
    simp only [Complex.re_sum,← pow_two,← Complex.ofReal_pow,Complex.ofReal_re]

theorem floor_scalar {c t d : ℝ} (y : I → ℝ) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ c)
    (ht : 1/3 ≤ t) (he : t = ∑ i, y i) (hd : t*t-∑ i, y i^2 ≤ d) (hu : d ≤ 332/10000) :
    272/1000 < c := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ y Finset.univ_nonempty
  have hh : ∑ i, y i^2 ≤ t*y j := by
    rw [he,Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => by
      rw [sq]; exact mul_le_mul_of_nonneg_left (hj i hi) (hy i).1
  have hm : 23/100 ≤ y j := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h.le (show 0 ≤ t by linarith)]
  have hs : ∑ i, y i^2 ≤ y j^2 + (t-y j)^2 := by
    rw [he,← Finset.add_sum_erase _ y (Finset.mem_univ j),
      ← Finset.add_sum_erase _ (fun i => y i^2) (Finset.mem_univ j),add_sub_cancel_left]
    apply add_le_add le_rfl
    rw [sq,Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => by
      rw [sq]; exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f:=y) (fun k _ => (hy k).1) hi) (hy i).1
  by_contra! hc
  have hq := (hy j).2.trans hc
  nlinarith only [hd,hu,hs,mul_le_mul_of_nonneg_left ht (hy j).1,
    mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hq),hq]

end Triangle

end OpenQuantumProblem15
