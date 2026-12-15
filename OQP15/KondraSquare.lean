module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.PPTBoundary
public import OQP15.RayleighData

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Kondra
open PurityContact

theorem scalar_square (n b : ℝ) (hn : 2 ≤ n) :
    ((n+1)/(n-1)+1)*b - n*n*((n+1)/(n-1))*b^2 ≤ 1/(n*n-1) := by
  have hp : 0 < n-1 := by linarith
  have hq : 0 < n*n-1 := by nlinarith
  apply le_of_mul_le_mul_right _ hq
  rw [div_mul_cancel₀ _ hq.ne']
  have he : (((n+1)/(n-1)+1)*b - n*n*((n+1)/(n-1))*b^2)*(n*n-1) =
      1-(n*(n+1)*b-1)^2 := by
    field_simp
    ring
  rw [he]
  exact sub_le_self _ (sq_nonneg _)

theorem square (n : ℕ) (hn : 2 ≤ n) :
    ∃ η : ℝ, 0 < η ∧ ∀ R : State n n, IsDensityMatrix R → IsPPT R →
      (∃ a b : ℝ, 0 < b ∧ a/b ≤ ((n:ℝ)+1)/(n-1)+η ∧ ∀ v : Vec n n, star v ⬝ᵥ v = 1 →
        b ≤ (star v ⬝ᵥ R.mulVec v).re ∧ (star v ⬝ᵥ R.mulVec v).re ≤ a) → IsSeparable R := by
  apply ratio_gain
  intro R hp hr _ hx
  obtain ⟨hd,b,_,hb⟩ := purity_bound hr (t:=((n:ℝ)+1)/(n-1)) hx
  exact (ppt_purity hn hn hp hr hd).not_ge (hb.trans (scalar_square _ b (by exact_mod_cast hn)))

end Kondra

end OpenQuantumProblem15
