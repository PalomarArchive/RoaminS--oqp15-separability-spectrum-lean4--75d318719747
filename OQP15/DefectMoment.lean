module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.Integrated
public import OQP15.Six

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.Design

variable {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

omit [DecidableEq n] [DecidableEq m] in
theorem trace_marginal (K : Matrix (n × m) (n × m) ℂ) : (marginal K).trace = K.trace := by
  simp only [trace,diag,marginal,Fintype.sum_prod_type]
  rw [Finset.sum_comm]

omit [DecidableEq m] in
theorem trace_tensor (K : Matrix (n × m) (n × m) ℂ) (B : Matrix m m ℂ) :
    (K * ((1 : Matrix n n ℂ) ⊗ₖ B)).trace = (marginal K * B).trace := by
  simp only [trace,diag,Matrix.mul_apply,kronecker_apply,marginal,Fintype.sum_prod_type,
    Matrix.one_apply,ite_mul,one_mul,zero_mul,mul_ite,mul_zero,
    Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
 
omit [DecidableEq n] [DecidableEq m] in
theorem marginal_bound {K : Matrix (n × m) (n × m) ℂ} (h : K.IsHermitian) :
    K.trace.re^2 ≤ (Fintype.card m : ℝ) * (marginal K * marginal K).trace.re := by
  have hh : (marginal K).IsHermitian := by
    rw [IsHermitian]
    ext i j
    simp only [conjTranspose_apply,marginal,star_sum,h.apply]
  rw [← trace_marginal K,Bridge.re_trace_mul_self hh]
  let B := marginal K
  have e : B.trace.re = ∑ i, (B i i).re := by simp [Matrix.trace,Complex.re_sum]
  rw [e]
  have hcs : (∑ i, (B i i).re)^2 ≤ (Fintype.card m : ℝ) * ∑ i, (B i i).re^2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => (B i i).re)
  apply hcs.trans
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  have he : (B i i).re^2 ≤ ‖B i i‖^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (B i i)) 2
  exact he.trans (Finset.single_le_sum (f := fun j => ‖B i j‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

/-- The witness-side second moment, at arbitrary scale. -/
theorem moment {N M : ℕ} {K : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ}
    {c : ℝ} (hk : K.PosSemidef) (hw : IsProductPositive ((c:ℂ) • 1 - K)) :
    (M:ℝ)*(K*K).trace.re + K.trace.re^2 ≤ (M:ℝ)*(N+1:ℝ)*c*K.trace.re := by
  have h : 0 ≤ (((c:ℂ) • 1 - K) * mix K).trace.re :=
    GurvitsBarnum.IsBlockPositive.trace_nonneg hw.2 (mix_psd hk)
  rw [sub_mul,Matrix.smul_mul,one_mul,trace_sub,trace_smul,mix,Matrix.mul_add,
    trace_add,trace_add,trace_tensor,trace_kronecker,trace_one,trace_marginal] at h
  simp [Complex.mul_re] at h
  have b := marginal_bound hk.isHermitian
  rw [Fintype.card_fin] at b
  linarith only [b,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) M)]

end OpenQuantumProblem15.Design
