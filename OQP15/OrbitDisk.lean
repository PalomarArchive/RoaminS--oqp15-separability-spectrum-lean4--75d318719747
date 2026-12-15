module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.OddSphere

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitWeight

open OddSphere

noncomputable def scale (z : ℂ) : ℂ := ((Real.sqrt (1+‖z‖^2))⁻¹ : ℝ)
noncomputable def firstRow (z : ℂ) : Fin 2 → ℂ := ![scale z,scale z*z]
noncomputable def secondRow (z : ℂ) : Fin 2 → ℂ := ![-scale z*star z,scale z]
noncomputable def spin (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i => if i=0 then firstRow z else secondRow z

theorem scale_continuous : Continuous scale := by
  unfold scale
  fun_prop (disch := intros; positivity)

theorem spin_continuous : Continuous spin := by
  have hc := scale_continuous
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [spin,firstRow,secondRow] <;> fun_prop

theorem spin_unit (z : ℂ) : spin z ∈ unitaryGroup _ ℂ := by
  have hr : (starRingEnd ℂ) (scale z)=scale z := by simp [scale]
  have hs : scale z^2*(1+z*star z)=1 := by
    rw [Complex.star_def,Complex.mul_conj',scale,← Complex.ofReal_pow,
      inv_pow,Real.sq_sqrt (by positivity),← Complex.ofReal_pow,← Complex.ofReal_one,
      ← Complex.ofReal_add,← Complex.ofReal_mul,inv_mul_cancel₀ (by positivity)]
  rw [Complex.star_def] at hs
  apply mem_unitaryGroup_iff.mpr
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Matrix.star_apply,spin,firstRow,secondRow,Fin.sum_univ_succ,
      hr] <;> first | ring1 | linear_combination hs

theorem equator_rows {z : ℂ} (hz : ‖z‖ = 1) :
    secondRow z = (-star z) • firstRow (-z) := by
  have hh : z*star z=1 := by rw [Complex.star_def,Complex.mul_conj',hz]; norm_num
  have he : scale (-z)=scale z := by simp [scale]
  rw [Complex.star_def] at hh
  funext i
  fin_cases i <;> simp [secondRow,firstRow,he] <;>
    first | ring1 | linear_combination -(scale z)*hh

theorem disk_zero (f : ℂ → ℂ) (hf : Continuous f)
    (ho : ∀ z, ‖z‖ = 1 → f (-z) = -f z) : ∃ z, f z=0 := by
  by_contra! hn
  obtain ⟨g,hg,he⟩ := lift_log f hf hn
  obtain ⟨z,hz,hi⟩ := equator g hg
  have hx : Complex.exp (g z - g (-z)) = -1 := by
    rw [Complex.exp_sub,he,he,ho z hz,div_neg,div_self (hn _)]
  have hp := congrArg Complex.re hx
  simp [Complex.exp_re,hi] at hp
  linarith [Real.exp_pos ((g z).re - (g (-z)).re)]

abbrev Basis2 := Matrix.unitaryGroup (Fin 2) ℂ

noncomputable def chart (z : ℂ) : Basis2 := ⟨spin z,spin_unit z⟩

theorem balance (f : Basis2 → ℂ) (hf : Continuous f)
    (ho : ∀ U V : Basis2, ∀ a b : ℂ, ‖a‖=1 → ‖b‖=1 →
      V.val 0 = a • U.val 1 → V.val 1 = b • U.val 0 → f V = -f U) :
    ∃ U : Basis2, f U=0 := by
  have hh : Continuous chart := spin_continuous.subtype_mk _
  suffices ∃ z : ℂ, f (chart z)=0 by
    obtain ⟨z,hz⟩ := this
    exact ⟨chart z,hz⟩
  apply disk_zero _ (hf.comp hh)
  intro z hz
  apply ho _ _ (-z) (star z) (by simpa) (by simpa)
  · change firstRow (-z) = (-z) • secondRow z
    rw [equator_rows hz,smul_smul,neg_mul_neg,Complex.star_def,Complex.mul_conj',hz]
    norm_num
  · change secondRow (-z) = star z • firstRow z
    rw [equator_rows (by simpa),neg_neg,star_neg,neg_neg]

end OrbitWeight
end OpenQuantumProblem15
