module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.SchmidtSwap
public import OQP15.SchmidtSpokes

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Schmidt
open PurityContact Compress

theorem all_gap {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) : gap n m := by
  apply gap_boundary hn hm
  intro R v h
  rcases le_total n m with hle|hle
  · exact ordered_exclusion hn hle h
  obtain ⟨hp,hr,ha,hd,hv,_,hk,_⟩ := h
  have hh : (partialTranspose (rev R)).det = 0 := by
    change (rev (partialTranspose R))ᵀ.det = 0
    rw [det_transpose,rev_det]
    exact exists_mulVec_eq_zero_iff.mp ⟨v,by intro hz; simp [hz] at hv,hk⟩
  obtain ⟨w,hw⟩ := boundary_of_zero (rev_closure hn hm hp) (rev_den hr)
    (rev_appt ha) (by rwa [rev_det]) hh
  exact ordered_exclusion hm hle hw

end Schmidt

theorem singular_pt_separable (N M : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (ρ : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)
    (hρ : IsDensityMatrix ρ) (hAPPT : IsAbsolutelyPPT ρ)
    (hsing : (partialTranspose ρ).det = 0) :
    IsSeparable ρ := by
  exact PurityContact.singular_of_gap (Schmidt.all_gap hN hM) hρ hAPPT hsing

/-- 3. Every entangled APPT state stays uniformly strictly inside both the state cone and the
ordinary PPT cone (PROOF_v4 §§6–7). Uses exact Euclidean unit vectors `star v ⬝ᵥ v = 1`. -/
theorem appt_entangled_interior_gap (N M : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (ρ : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ),
      IsDensityMatrix ρ → IsAbsolutelyPPT ρ → ¬ IsSeparable ρ →
      (∀ v : Fin N × Fin M → ℂ, (star v ⬝ᵥ v) = 1 → ε ≤ (star v ⬝ᵥ ρ.mulVec v).re) ∧
      (∀ v : Fin N × Fin M → ℂ, (star v ⬝ᵥ v) = 1 →
        ε ≤ (star v ⬝ᵥ (partialTranspose ρ).mulVec v).re) := by
  exact Schmidt.all_gap hN hM

end OpenQuantumProblem15
