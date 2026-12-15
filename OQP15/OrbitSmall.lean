module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.OrbitDual

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitWeight

noncomputable def off (i j k l : ℂ) := i*star j+k*star l

theorem off_det (i j k l : ℂ) :
    width i k*width j l-‖off i j k l‖^2=‖det2 i j k l‖^2 := by
  have hw := wedge j l i k
  rw [show det2 j l i k = -det2 i j k l by unfold det2; ring,norm_neg] at hw
  unfold width off
  rw [mul_comm i,mul_comm k]
  linarith only [hw]

theorem off_sum (i j k l u v : ℂ) :
    ‖ip2 i j u v‖^2+‖ip2 k l u v‖^2=form2 (width i k) (width j l) (off i j k l) u v := by
  unfold form2 off width ip2
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat,
    bil_cast,← Complex.mul_conj',Complex.star_def,map_add,map_mul,starRingEnd_self_apply]
  ring

theorem adj_form (i j k l a b : ℂ) (C h : ℝ) :
    adjRow a b i j k l C h=form2 (C+width j l) (C-h+width i k) (-off i j k l) a b := by
  unfold adjRow form2 off width det2
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_ofNat,bil_cast,← Complex.mul_conj',Complex.star_def,map_add,map_mul,
    map_sub,map_neg,starRingEnd_self_apply]
  ring

theorem minor_identity (i j k l : ℂ) (C h : ℝ) (hu : width i j+width k l=1) :
    determinant i j k l C h=(C-h+width i k)*(C+width j l)-‖off i j k l‖^2 := by
  unfold determinant
  rw [← off_det]
  have hs : width i k+width j l=1 := by unfold width at hu ⊢; linarith
  linear_combination -C*hs

theorem minor_pos {i j k l : ℂ} {C h : ℝ} (hc : 0 < C) (hh : h<C)
    (hu : width i j+width k l=1) : 0 < determinant i j k l C h := by
  have he : width j l ≤ 1 := by
    unfold width at hu ⊢
    linarith only [hu,sq_nonneg ‖i‖,sq_nonneg ‖k‖]
  have hl : 0 ≤ width j l := by unfold width; positivity
  unfold determinant
  linarith only [mul_pos hc (sub_pos.mpr hh),mul_le_mul_of_nonneg_right hh.le hl,
    mul_le_of_le_one_right hc.le he,sq_nonneg ‖det2 i j k l‖]

theorem test_row {i j k l : ℂ} {C h : ℝ} (hc : 0 < C) (hh : h<C)
    (hu : width i j+width k l=1) (u v p q : ℂ) :
    determinant i j k l C h*(2*(bil p u+bil q v)-
      ((C-h)*‖u‖^2+C*‖v‖^2+(‖ip2 i j u v‖^2+‖ip2 k l u v‖^2))) ≤
      adjRow p q i j k l C h := by
  have hp : 0 < C+width j l := by unfold width; positivity
  have he := dual2 hp (minor_pos hc hh hu) (minor_identity i j k l C h hu) u v p q
  rw [adj_form,off_sum]
  apply le_of_eq_of_le _ he
  unfold form2
  ring

end OrbitWeight
end OpenQuantumProblem15
