module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.Frobenius
public import OQP15.Contact

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace PurityContact

abbrev State (n m : ℕ) := Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ
variable {n m : ℕ}

theorem separate (hn : 0 < n) (hm : 0 < m) {R : State n m}
    (hr : IsDensityMatrix R) (hns : ¬ IsSeparable R) :
    ∃ W : State n m, IsProductPositive W ∧ W.trace.re = 1 ∧ (W * R).trace.re < 0 := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨V,hv,hp,hneg⟩ := GurvitsBarnum.exists_blockPositive_separating hr.1.isHermitian
    (fun h => hns (Bridge.isSeparable_of_gurvitsBarnum h hr.2))
  have hv0 : 0 ≤ V.trace.re := GurvitsBarnum.Witness.trace_re_nonneg_of_blockPositive
    (fun _ hφ h1 => GurvitsBarnum.contractionBound_of_isPositiveMap hφ h1) hv hp
  have ht : 0 < V.trace.re := by
    refine lt_of_le_of_ne hv0 ?_
    intro he
    have hs := GurvitsBarnum.sum_norm_sq_le_trace_sq_of_blockPositive hv hp
    rw [← he,zero_pow (by decide : (2:ℕ) ≠ 0)] at hs
    have hc := (Bridge.norm_trace_mul_sq_le V R).trans
      (mul_nonpos_of_nonpos_of_nonneg hs (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _))
    exact (sq_pos_of_pos (norm_pos_iff.mpr (show (V*R).trace ≠ 0 from fun h =>
      by rw [h,Complex.zero_re] at hneg; exact (lt_irrefl _) hneg))).not_ge hc
  refine ⟨V.trace.re⁻¹ • V,⟨?_,?_⟩,?_,?_⟩
  · rw [IsHermitian,conjTranspose_smul,hv.eq,star_trivial]
  · intro a b
    change 0 ≤ (star (GurvitsBarnum.kroneckerVec a b) ⬝ᵥ
      (V.trace.re⁻¹ • V).mulVec (GurvitsBarnum.kroneckerVec a b)).re
    rw [Matrix.smul_mulVec,dotProduct_smul]
    simpa [Complex.real_smul] using mul_nonneg (inv_nonneg.mpr ht.le) (hp a b)
  · rw [Matrix.trace_smul,Complex.real_smul]
    simp [ht.ne']
  · rw [Matrix.smul_mul,Matrix.trace_smul,Complex.real_smul]
    simpa using mul_neg_of_pos_of_neg (inv_pos.mpr ht) hneg

noncomputable def residual (W R : State n m) (p : ℝ) : State n m :=
  W + p • R - 1

theorem residual_identity {W R : State n m} (hw : W.trace.re = 1)
    (hr : R.trace = 1) (p : ℝ) :
    (residual W R p * residual W R p).trace.re =
      (W*W).trace.re + p^2*(R*R).trace.re + 2*p*(W*R).trace.re -
        2 - 2*p + (n:ℝ)*m := by
  have hc : (R*W).trace = (W*R).trace := trace_mul_comm _ _
  simp only [residual,sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_one,
    Matrix.smul_mul,Matrix.mul_smul,trace_add,trace_sub,trace_smul,trace_one,
    Fintype.card_prod,Fintype.card_fin,hc,hr,Complex.real_smul]
  simp [hw]
  ring

/-- A detecting witness near the purity sphere must nearly saturate the Frobenius
inequality and be close to the same contact matrix. The bound controls their sum. -/
theorem near (hn : 2 ≤ n) (hm : 2 ≤ m) {R : State n m} {η : ℝ}
    (hr : IsDensityMatrix R) (hns : ¬ IsSeparable R)
    (hb : (R*R).trace.re ≤ 1 / ((n:ℝ)*m-1)+η) :
    ∃ W : State n m, IsProductPositive W ∧ W.trace.re = 1 ∧ (W*R).trace.re < 0 ∧
      0 ≤ 1-(W*W).trace.re ∧
      1-(W*W).trace.re + (∑ i, ∑ j, ‖residual W R ((n:ℝ)*m-1) i j‖^2) <
        ((n:ℝ)*m-1)^2*η := by
  obtain ⟨W,hw,ht,hneg⟩ := separate (by omega : 0 < n) (by omega : 0 < m) hr hns
  refine ⟨W,hw,ht,hneg,?_,?_⟩
  · have h := bp_frobenius_sq_le_trace_sq W hw
    rw [ht,one_pow] at h
    exact sub_nonneg.mpr h
  · let p := (n:ℝ)*m-1
    have hp : 0 < p := by
      have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
      have hm' : 2 ≤ (m:ℝ) := by exact_mod_cast hm
      unfold p
      nlinarith
    have hH : (residual W R p).IsHermitian := by
      rw [residual,IsHermitian,conjTranspose_sub,conjTranspose_add,conjTranspose_smul,
        hw.1.eq,hr.1.isHermitian.eq,star_trivial,conjTranspose_one]
    rw [← Bridge.re_trace_mul_self hH,residual_identity ht hr.2]
    have h := mul_le_mul_of_nonneg_left hb (sq_nonneg p)
    have hdiv : p^2 * (1/p) = p := by field_simp
    change p ^ 2 * (R * R).trace.re ≤ p ^ 2 * (1 / p + η) at h
    rw [mul_add,hdiv] at h
    have hlt := mul_neg_of_pos_of_neg hp hneg
    unfold p at h hlt ⊢
    linarith only [h,hlt]

end PurityContact
end OpenQuantumProblem15
