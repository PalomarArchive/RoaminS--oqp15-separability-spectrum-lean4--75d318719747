module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Mathlib

@[expose] public section

open scoped Matrix Kronecker ComplexOrder

namespace OpenQuantumProblem15

/-!
# Verbatim Definitions from `google-deepmind/formal-conjectures` for Open Quantum Problem 15

The six definitions below (`IsDensityMatrix`, `partialTranspose`, `IsPPT`, `IsSeparable`,
`IsAbsolutelySeparable`, `IsAbsolutelyPPT`) are reproduced verbatim from
`FormalConjectures/OpenQuantumProblems/15.lean` (Apache-2.0). DO NOT modify them.
-/

variable {n m : Type*} [Fintype n] [Fintype m]

/-- A density matrix is a positive semidefinite complex matrix with trace `1`. -/
def IsDensityMatrix {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The transpose $\rho^\Gamma$ on the second factor, defined by
$(X \otimes Y)^\Gamma = X \otimes Y^\intercal$ on simple tensors and extended linearly. -/
def partialTranspose (ρ : Matrix (n × m) (n × m) ℂ) : Matrix (n × m) (n × m) ℂ :=
  fun i j => ρ (i.1, j.2) (j.1, i.2)

/-- A state has a positive transpose on the second factor (is PPT) if $\rho^\Gamma \succeq 0$. -/
def IsPPT (ρ : Matrix (n × m) (n × m) ℂ) : Prop :=
  (partialTranspose ρ).PosSemidef

/-- A state on $\mathbb{C}^n \otimes \mathbb{C}^m$ is separable if it is a convex combination
$\sum_i p_i\, \alpha_i \otimes \beta_i$ of products of density matrices. By Carathéodory's theorem,
finite sums suffice. -/
def IsSeparable (ρ : Matrix (n × m) (n × m) ℂ) : Prop :=
  ∃ (r : ℕ) (p : Fin r → ℝ) (α : Fin r → Matrix n n ℂ) (β : Fin r → Matrix m m ℂ),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, IsDensityMatrix (α i)) ∧
      (∀ i, IsDensityMatrix (β i)) ∧ ρ = ∑ i, p i • (α i ⊗ₖ β i)

variable [DecidableEq n] [DecidableEq m]

/-- A state $\rho$ is absolutely separable (separable from spectrum) if $U \rho U^\dagger$ is
separable for every unitary $U$. -/
def IsAbsolutelySeparable (ρ : Matrix (n × m) (n × m) ℂ) : Prop :=
  ∀ U ∈ Matrix.unitaryGroup (n × m) ℂ, IsSeparable (U * ρ * star U)

/-- A state $\rho$ is absolutely PPT (PPT from spectrum) if $U \rho U^\dagger$ is PPT for every
unitary $U$. -/
def IsAbsolutelyPPT (ρ : Matrix (n × m) (n × m) ℂ) : Prop :=
  ∀ U ∈ Matrix.unitaryGroup (n × m) ℂ, IsPPT (U * ρ * star U)

/-!
## Shared Comparator Helper Definitions (Rule O9 — mirrored identically in Challenge.lean)
-/

/-- A Hermitian matrix `W` on `ℂ^n ⊗ ℂ^m` is block-positive (product-positive) if
`⟨a ⊗ b | W | a ⊗ b⟩ ≥ 0` for all local vectors `a, b`. -/
def IsProductPositive {N M : ℕ} (W : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ) : Prop :=
  W.IsHermitian ∧ ∀ (a : Fin N → ℂ) (b : Fin M → ℂ),
    0 ≤ (star (fun p : Fin N × Fin M => a p.1 * b p.2) ⬝ᵥ
          W.mulVec (fun p => a p.1 * b p.2)).re

def rankOne {ι : Type*} (v : ι → ℂ) : Matrix ι ι ℂ :=
  fun i j => v i * star (v j)

noncomputable def canonicalVec1 (i : Fin 3 × Fin 3) : ℂ :=
  match i.1.val, i.2.val with
  | 0, 1 => ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  | 1, 0 => ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  | _, _ => 0

noncomputable def canonicalVec2 (i : Fin 3 × Fin 3) : ℂ :=
  match i.1.val, i.2.val with
  | 0, 2 => ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  | 2, 0 => ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  | _, _ => 0

noncomputable def canonicalWitnessVec (i : Fin 3 × Fin 3) : ℂ :=
  match i.1.val, i.2.val with
  | 0, 0 => ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  | 1, 1 => (-(1 / 2 : ℝ) : ℂ)
  | 2, 2 => (-(1 / 2 : ℝ) : ℂ)
  | _, _ => 0

noncomputable def canonicalSupportingWitness : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  partialTranspose (rankOne canonicalWitnessVec)

noncomputable def contactCornerW5 (i : Fin 3 × Fin 3) : ℝ :=
  match i.1.val, i.2.val with
  | 0, 0 => -107518241 / 259840000
  | 0, 1 => -12853007 / 46400000
  | 0, 2 => -37843001 / 185600000
  | 1, 0 => 179217011 / 1299200000
  | 1, 1 => 268519029 / 1299200000
  | 1, 2 => 71683813 / 259840000
  | 2, 0 => 403369083 / 1299200000
  | 2, 1 => 537023101 / 1299200000
  | 2, 2 => 102147017 / 185600000
  | _, _ => 0

noncomputable def contactCornerV7 (i : Fin 3 × Fin 3) : ℝ :=
  match i.1.val, i.2.val with
  | 0, 0 => -53747983 / 129920000
  | 0, 1 => -6754441 / 23200000
  | 0, 2 => -15475063 / 92800000
  | 1, 0 => 89713693 / 649600000
  | 1, 1 => 132520827 / 649600000
  | 1, 2 => 35865419 / 129920000
  | 2, 0 => 202730229 / 649600000
  | 2, 1 => 264941363 / 649600000
  | 2, 2 => 49508071 / 92800000
  | _, _ => 0

noncomputable def contactCornerV8 (i : Fin 3 × Fin 3) : ℝ :=
  match i.1.val, i.2.val with
  | 0, 0 => -51149583 / 129920000
  | 0, 1 => -7218441 / 23200000
  | 0, 2 => -109253441 / 649600000
  | 1, 0 => 89713693 / 649600000
  | 1, 1 => 132520827 / 649600000
  | 1, 2 => 35865419 / 129920000
  | 2, 0 => 202730229 / 649600000
  | 2, 1 => 264941363 / 649600000
  | 2, 2 => 347484497 / 649600000
  | _, _ => 0

end OpenQuantumProblem15
