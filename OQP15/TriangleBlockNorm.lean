module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.SchmidtGap
public import OQP15.TriangleFlow

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

open GurvitsBarnum GurvitsBarnum.Contr
noncomputable def F2 {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :=
  ∑ i, ∑ j, ‖A i j‖^2

theorem F2_nn {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) : 0 ≤ F2 A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem F2_adj {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) : F2 Aᴴ = F2 A := by
  unfold F2
  rw [Finset.sum_comm]
  simp

theorem F2_trace {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    (A*Aᴴ).trace.re = F2 A := by
  simp only [F2,Matrix.trace,Matrix.diag,Matrix.mul_apply,conjTranspose_apply,
    Complex.star_def,Complex.mul_conj',← Complex.ofReal_pow,Complex.re_sum,Complex.ofReal_re]

variable {n m : ℕ} {W : State n m} {A X : Sq m}

theorem dual_frob :
    ∃ X : Sq m, Bdd 1 X ∧ ((A*X).trace.re)^2 = F2 A := by
  by_cases hz : F2 A = 0
  · exact ⟨0,fun u v => by
      rw [Matrix.zero_mulVec,dotProduct_zero,norm_zero]
      exact mul_nonneg (mul_nonneg zero_le_one (vn_nonneg _)) (vn_nonneg _),by simp [hz]⟩
  let c := Real.sqrt (F2 A)
  have hc : 0 < c := Real.sqrt_pos.mpr ((F2_nn _).lt_of_ne (Ne.symm hz))
  have he : c^2 = F2 A := Real.sq_sqrt (F2_nn A)
  have hb : Bdd c Aᴴ :=
    norm_dot_mulVec_le_of_sum_norm_sq_le Aᴴ hc.le
      (show F2 Aᴴ ≤ c^2 by rw [F2_adj,he])
  have hh := bdd_smul c⁻¹ (inv_nonneg.mpr hc.le) hb
  rw [inv_mul_cancel₀ hc.ne'] at hh
  refine ⟨_,hh,?_⟩
  rw [Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.re_ofReal_mul,F2_trace,← he]
  field_simp

end Triangle

end OpenQuantumProblem15
