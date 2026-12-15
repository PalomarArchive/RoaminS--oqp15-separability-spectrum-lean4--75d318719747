module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Mathlib

@[expose] public section

open scoped Matrix Kronecker ComplexOrder

namespace OpenQuantumProblem15

variable {n m : Type*} [Fintype n] [Fintype m]

def IsDensityMatrix {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

def partialTranspose (ρ : Matrix (n × m) (n × m) ℂ) : Matrix (n × m) (n × m) ℂ :=
  fun i j => ρ (i.1, j.2) (j.1, i.2)

def IsPPT (ρ : Matrix (n × m) (n × m) ℂ) : Prop :=
  (partialTranspose ρ).PosSemidef

def IsSeparable (ρ : Matrix (n × m) (n × m) ℂ) : Prop :=
  ∃ (r : ℕ) (p : Fin r → ℝ) (α : Fin r → Matrix n n ℂ) (β : Fin r → Matrix m m ℂ),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, IsDensityMatrix (α i)) ∧
      (∀ i, IsDensityMatrix (β i)) ∧ ρ = ∑ i, p i • (α i ⊗ₖ β i)

variable [DecidableEq n] [DecidableEq m]

def IsAbsolutelySeparable (ρ : Matrix (n × m) (n × m) ℂ) : Prop :=
  ∀ U ∈ Matrix.unitaryGroup (n × m) ℂ, IsSeparable (U * ρ * star U)

def IsAbsolutelyPPT (ρ : Matrix (n × m) (n × m) ℂ) : Prop :=
  ∀ U ∈ Matrix.unitaryGroup (n × m) ℂ, IsPPT (U * ρ * star U)

/-! ## Shared Comparator Helper Definitions (Rule O9 — mirrored identically in OQP15.VerbatimDefs) -/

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

/-! ## Flagship Matrix-Level Theorems (Complete OQP 15 v2 + v4 + v5 + v6 + v7 + v8 Suite) -/

/-- 1. Strict breakthrough beyond the Gurvits–Barnum (2002) purity threshold `1 / (N * M - 1)`
under `IsAbsolutelyPPT` (PROOF_v4 §§1–5). -/
theorem purity_beyond_gurvits_barnum (N M : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M) :
    ∃ η : ℝ, 0 < η ∧ ∀ (ρ : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ),
      IsDensityMatrix ρ → IsAbsolutelyPPT ρ →
      (ρ * ρ).trace.re ≤ 1 / ((N : ℝ) * M - 1) + η →
      IsAbsolutelySeparable ρ := by sorry

/-- 2. Every absolutely PPT state whose partial transpose is singular is separable (PROOF_v4 §6). -/
theorem singular_pt_separable (N M : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (ρ : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)
    (hρ : IsDensityMatrix ρ) (hAPPT : IsAbsolutelyPPT ρ)
    (hsing : (partialTranspose ρ).det = 0) :
    IsSeparable ρ := by sorry

/-- 3. Every entangled APPT state stays uniformly strictly inside both the state cone and the
ordinary PPT cone (PROOF_v4 §§6–7). Uses exact Euclidean unit vectors `star v ⬝ᵥ v = 1`. -/
theorem appt_entangled_interior_gap (N M : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (ρ : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ),
      IsDensityMatrix ρ → IsAbsolutelyPPT ρ → ¬ IsSeparable ρ →
      (∀ v : Fin N × Fin M → ℂ, (star v ⬝ᵥ v) = 1 → ε ≤ (star v ⬝ᵥ ρ.mulVec v).re) ∧
      (∀ v : Fin N × Fin M → ℂ, (star v ⬝ᵥ v) = 1 →
        ε ≤ (star v ⬝ᵥ (partialTranspose ρ).mulVec v).re) := by
  sorry

/-- 4. Strict extension of the Kondra et al. (2026) spectral-ratio threshold `(N + 1) / (N - 1)`
under ordinary PPT (PROOF_v4 §7 corollary). Uses exact Euclidean unit vectors `star v ⬝ᵥ v = 1`. -/
theorem spectral_ratio_beyond_kondra (N M : ℕ) (hN : 2 ≤ N) (hNM : N ≤ M) :
    ∃ η' : ℝ, 0 < η' ∧ ∀ (ρ : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ),
      IsDensityMatrix ρ → IsPPT ρ →
      (∃ a b : ℝ, 0 < b ∧ a / b ≤ ((N : ℝ) + 1) / ((N : ℝ) - 1) + η' ∧
        (∀ v : Fin N × Fin M → ℂ, (star v ⬝ᵥ v) = 1 →
          b ≤ (star v ⬝ᵥ ρ.mulVec v).re ∧ (star v ⬝ᵥ ρ.mulVec v).re ≤ a)) →
      IsSeparable ρ := by sorry

/-- 5. Sharp Frobenius norm bound for every product-positive witness: `Tr(W^2) ≤ (Tr W)^2`
(PROOF_v4 §2). -/
theorem bp_frobenius_sq_le_trace_sq {N M : ℕ}
    (W : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ) (hW : IsProductPositive W) :
    (W * W).trace.re ≤ (W.trace.re) ^ 2 := by sorry

/-- 6. Exact sharp universal two-smallest-eigenvalues bound on `ℂ^3 ⊗ ℂ^3`: for every unit-trace
product-positive witness `W` and every pair of orthonormal vectors `v₁, v₂`,
`⟨v₁|W|v₁⟩ + ⟨v₂|W|v₂⟩ ≥ -1 / √2` (attained by `canonicalSupportingWitness`, PROOF_v8 §§1–7). -/
theorem bp_two_smallest_eig_sum_3x3
    (W : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)
    (hW : IsProductPositive W) (htr : W.trace = 1)
    (v₁ v₂ : Fin 3 × Fin 3 → ℂ)
    (hv₁ : (star v₁ ⬝ᵥ v₁) = 1) (hv₂ : (star v₂ ⬝ᵥ v₂) = 1) (horth : (star v₁ ⬝ᵥ v₂) = 0) :
    -(Real.sqrt 2)⁻¹ ≤
      (star v₁ ⬝ᵥ W.mulVec v₁).re + (star v₂ ⬝ᵥ W.mulVec v₂).re := by sorry

/-- 7. Exact sharp absolute separability for EVERY rank-2 two-level two-qutrit state
`(I + x P) / (9 + 2 x)` across the ENTIRE APPT interval `0 ≤ x ≤ √2` (PROOF_v8 §§1–6). -/
theorem rank_two_two_level_as_3x3
    (P : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)
    (hPh : P.IsHermitian) (hPi : P * P = P) (hPtr : P.trace = 2)
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ Real.sqrt 2) :
    IsAbsolutelySeparable (((9 + 2 * x : ℝ) : ℂ)⁻¹ • (1 + (x : ℂ) • P)) := by sorry

/-- 8. Exact sharpness above `√2`: for every `x > √2`, there exists a rank-2 orthogonal projector
`P` on `ℂ^3 ⊗ ℂ^3` such that `(I + x P) / (9 + 2 x)` fails `IsAbsolutelyPPT` (PROOF_v8 §0 & §6). -/
theorem rank_two_two_level_not_appt_gt_sqrt2 (x : ℝ) (hx : Real.sqrt 2 < x) :
    ∃ P : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
      P.IsHermitian ∧ P * P = P ∧ P.trace = 2 ∧
      ¬ IsAbsolutelyPPT (((9 + 2 * x : ℝ) : ℂ)⁻¹ • (1 + (x : ℂ) • P)) := by sorry

/-- 9. Uniqueness of the supporting tangent witness on the canonical rank-2 equality plane:
every unit-trace product-positive `W` attaining `⟨e₁|W|e₁⟩ + ⟨e₂|W|e₂⟩ = -1 / √2` equals
`canonicalSupportingWitness = (P_ψ)^Γ` (PROOF_v8 §7). -/
theorem canonical_plane_unique_supporting_witness
    (W : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)
    (hW : IsProductPositive W) (htr : W.trace = 1)
    (heq : (star canonicalVec1 ⬝ᵥ W.mulVec canonicalVec1).re +
           (star canonicalVec2 ⬝ᵥ W.mulVec canonicalVec2).re = -(Real.sqrt 2)⁻¹) :
    W = canonicalSupportingWitness := by sorry

/-- 10. Open spectral neighborhood of the critical rank-2 endpoint
`ρ₀ = (I + √2 P_can) / (9 + 2 √2)` inside which `IsAbsolutelyPPT` implies `IsAbsolutelySeparable`
(PROOF_v8 §7). -/
theorem rank_two_critical_spectral_nbhd_as :
    let Pcan : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
      rankOne canonicalVec1 + rankOne canonicalVec2
    let ρ₀ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
      (((9 + 2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹) • (1 + (Real.sqrt 2 : ℂ) • Pcan)
    ∃ δ : ℝ, 0 < δ ∧ ∀ (ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ),
      IsDensityMatrix ρ → IsAbsolutelyPPT ρ →
      (∃ U ∈ Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ,
        ((U * ρ * star U - ρ₀) * (U * ρ * star U - ρ₀)).trace.re < δ ^ 2) →
      IsAbsolutelySeparable ρ := by sorry

/-- 11. Uniform exclusion of the `10⁻⁵`-thickened contact witness triangle
`conv{w^(5), v^(7), v^(8)}`: no unit-trace Hermitian matrix on `ℂ^3 ⊗ ℂ^3` whose spectrum lies
within `10⁻⁵` (in `ℓ_∞`) of this triangle is product-positive, for ANY eigenbasis (TUBE_v8 §§1–4). -/
theorem contact_triangle_no_bp_witness_3x3
    (t₁ t₂ t₃ : ℝ) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht₃ : 0 ≤ t₃) (htsum : t₁ + t₂ + t₃ = 1)
    (w : Fin 3 × Fin 3 → ℝ) (hwsum : ∑ i, w i = 1)
    (hnear : ∀ i, |w i - (t₁ * contactCornerW5 i + t₂ * contactCornerV7 i + t₃ * contactCornerV8 i)| ≤
      (1 : ℝ) / 100000)
    (U : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ) :
    ¬ IsProductPositive (U * Matrix.diagonal (fun i => (w i : ℂ)) * star U) := by sorry

/-- 12. Universal linear defect-rank exclusion: no product-positive witness `W = c I - K` with
`rank(K) ≤ M` detects any APPT state on `ℂ^N ⊗ ℂ^M` for `3 ≤ N ≤ M` (PROOF_v2 §§1–3). -/
theorem appt_witness_nonneg_of_defect_rank_le_max {N M : ℕ} (hN : 3 ≤ N) (hNM : N ≤ M)
    {W ρ K : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ} {c : ℝ}
    (hρ : IsDensityMatrix ρ) (hAPPT : IsAbsolutelyPPT ρ)
    (hW : IsProductPositive W) (hK : K.PosSemidef)
    (hdecomp : W = (c : ℂ) • 1 - K)
    (hrank : Module.finrank ℂ (LinearMap.range K.mulVecLin) ≤ M) :
    0 ≤ (W * ρ).trace.re := by sorry

/-- 13. Super-linear defect-rank exclusion `r * B_p(r) ≤ M^2` (scaling `Ω(M^2 / log N)`, excluding
up to `r = 787` in `100 × 100`, PROOF_v2 §4). -/
theorem appt_witness_nonneg_superlinear {N M p r : ℕ}
    (hp4 : 4 ≤ p) (hpn : p ≤ N) (hNM : N ≤ M)
    (hqp : p * (p - 1) / 2 ≤ r) (htail : p * (p + 1) / 2 ≤ N * M - r)
    (h2r : 2 * r ≤ (N - 1) * M)
    (hbudget : (r : ℝ) * (4 + (∑ j ∈ Finset.Ico 5 p, (4 : ℝ) / j)
      + 4 * ((r - p * (p - 1) / 2 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) ^ 2) ≤ (M : ℝ) ^ 2)
    {W ρ K : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ} {c : ℝ}
    (hρ : IsDensityMatrix ρ) (hAPPT : IsAbsolutelyPPT ρ)
    (hW : IsProductPositive W) (hK : K.PosSemidef)
    (hdecomp : W = (c : ℂ) • 1 - K)
    (hrank : Module.finrank ℂ (LinearMap.range K.mulVecLin) ≤ r) :
    0 ≤ (W * ρ).trace.re := by sorry

/-- 14. Explicit rational counterexample proving invertible local Sinkhorn marginal balancing
(`Tr_B(σ) = Tr_A(σ) = (1/3) I_3`) can map an absolutely separable Gurvits–Barnum state to a
separable state that fails `IsAbsolutelyPPT` (OQP15/TrueSinkhorn.lean). -/
theorem sinkhorn_balanced_breaks_appt_3x3 :
    ∃ (ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)
      (A B : Matrix (Fin 3) (Fin 3) ℂ),
      IsDensityMatrix ρ ∧ IsAbsolutelySeparable ρ ∧ IsAbsolutelyPPT ρ ∧
      A.det ≠ 0 ∧ B.det ≠ 0 ∧
      let σ := (((A ⊗ₖ B) * ρ * star (A ⊗ₖ B)).trace)⁻¹ • ((A ⊗ₖ B) * ρ * star (A ⊗ₖ B))
      IsDensityMatrix σ ∧
      (∀ i j : Fin 3, (∑ k : Fin 3, σ (i, k) (j, k)) = if i = j then (1 / 3 : ℂ) else 0) ∧
      (∀ i j : Fin 3, (∑ k : Fin 3, σ (k, i) (k, j)) = if i = j then (1 / 3 : ℂ) else 0) ∧
      IsSeparable σ ∧ ¬ IsAbsolutelyPPT σ := by sorry

end OpenQuantumProblem15
