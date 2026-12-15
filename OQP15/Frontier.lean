module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.VerbatimDefs

@[expose] public section

open scoped Matrix Kronecker ComplexOrder

namespace OpenQuantumProblem15

variable {N M : ℕ}

/-- A linear product test extends to the precise finite convex hull in the contract. -/
theorem witness_nonneg
    (F : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ →ₗ[ℝ] ℝ)
    (hF : ∀ (A : Matrix (Fin N) (Fin N) ℂ) (B : Matrix (Fin M) (Fin M) ℂ),
      IsDensityMatrix A → IsDensityMatrix B → 0 ≤ F (A ⊗ₖ B))
    {ρ : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ}
    (h : IsSeparable ρ) : 0 ≤ F ρ := by
  obtain ⟨r, p, a, b, hp, _, ha, hb, rfl⟩ := h
  rw [map_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  exact mul_nonneg (hp i) (hF _ _ (ha i) (hb i))

/-- The remaining data for a strict witness certificate, including its orbit. -/
theorem refutation_of_witness
    (ρ U : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)
    (hρ : IsDensityMatrix ρ) (hP : IsAbsolutelyPPT ρ)
    (hU : U ∈ Matrix.unitaryGroup (Fin N × Fin M) ℂ)
    (F : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ →ₗ[ℝ] ℝ)
    (hF : ∀ (A : Matrix (Fin N) (Fin N) ℂ) (B : Matrix (Fin M) (Fin M) ℂ),
      IsDensityMatrix A → IsDensityMatrix B → 0 ≤ F (A ⊗ₖ B))
    (hneg : F (U * ρ * star U) < 0) :
    ¬ (∀ (n m : ℕ) (σ : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ),
      IsDensityMatrix σ → IsAbsolutelyPPT σ → IsAbsolutelySeparable σ) := by
  intro hall
  exact hneg.not_ge (witness_nonneg F hF (hall N M ρ hρ hP U hU))

namespace Bounds

/-- Scalar bound after the symmetric/antisymmetric trace split. -/
theorem schmidt_bound (a b c D : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hD : 7/12 ≤ D) (h : a^2+b^2+c^2=1) :
    a*b+a*c+b*c-D*(b*c)-(1+D)*c^2 ≤ 2/3 := by
  have hp := mul_nonneg (sub_nonneg.mpr hD) (mul_nonneg hb hc)
  have hq := mul_nonneg (show 0 ≤ D by linarith) (sq_nonneg c)
  linarith [sq_nonneg (4*a-3*b-3*c), sq_nonneg (b-2*c), sq_nonneg c]

theorem rankFourCut (x : ℝ) (hx : 0 ≤ x) (h : 0 ≤ 4+2*x-4*x^2) :
    4*(1+x)/(9+4*x) < 323/500 := by
  rw [div_lt_iff₀ (by positivity : 0 < 9 + 4*x)]
  by_contra! hbad
  have h1 : 0 ≤ x-907/708 := by linarith
  nlinarith [mul_nonneg h1 h1]

theorem momentContradiction (E A R t det : ℝ) (he : 0 ≤ E)
    (hA : 128/9+8/3*E ≤ A) (hR : 64/9+E/3 ≤ R) (ht : 16/9 ≤ t)
    (hid : 720*det = 120-18*(32/3+E)+2*(A+3*R+t))
    (hcap : 720*det ≤ 360*(323/500)*((323/500)^2+(1-323/500)^2-8/15-E/20)) :
    False := by
  linarith

end Bounds
end OpenQuantumProblem15
