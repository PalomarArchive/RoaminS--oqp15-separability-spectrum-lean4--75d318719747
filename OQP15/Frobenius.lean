module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.GB.Purity

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
namespace OpenQuantumProblem15

theorem bp_frobenius_sq_le_trace_sq {N M : ℕ}
    (W : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ) (hW : IsProductPositive W) :
    (W * W).trace.re ≤ (W.trace.re) ^ 2 := by
  rw [Bridge.re_trace_mul_self hW.1]
  exact GurvitsBarnum.sum_norm_sq_le_trace_sq_of_blockPositive hW.1 hW.2

end OpenQuantumProblem15
