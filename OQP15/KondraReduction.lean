module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.KondraEquality
public import OQP15.BoundaryReduction

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Kondra
open PurityContact
variable {n m : ℕ}

theorem ratio_singular (hn : 2 ≤ n) (hm : 2 ≤ m)
    {R : State n m} (hp : R ∈ closure (pptBad n m)) (hr : IsDensityMatrix R)
    (hx : Test R (((n:ℝ)+1)/(n-1))) : (partialTranspose R).det = 0 := by
  obtain ⟨W,hw,ht,hg,_,_⟩ := ppt_witness hn hm hp
  obtain ⟨c,hc,h⟩ := centered hn hr hx
  have hm' : 0 < m := by omega
  have he := le_antisymm hg (pairing_nonneg hn hm' hr hx hw)
  have hh : (((n:ℝ):ℂ) • (1 : State n m) - (c:ℂ) • R).IsHermitian := by
    rw [IsHermitian,conjTranspose_sub,conjTranspose_smul,conjTranspose_smul,
      conjTranspose_one,hr.1.isHermitian.eq]
    simp
  have ha : IsPPT R := (closed_ratio hn hm' hr hx).ppt
  refine det_pt_of_positive_witness ha (equality_pt hm' hw hh h ?_) ht hg
  rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,mul_one,trace_sub,trace_smul,
    trace_smul,Complex.sub_re,smul_eq_mul,smul_eq_mul,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul,he,mul_zero,sub_zero]

theorem reduce (hn : 2 ≤ n) (hm : 2 ≤ m) (hx : ∀ (R : State n m) v, Boundary R v → False) :
    ∃ η : ℝ, 0 < η ∧ ∀ R : State n m, IsDensityMatrix R → IsPPT R →
      (∃ a b : ℝ, 0 < b ∧ a/b ≤ ((n:ℝ)+1)/(n-1)+η ∧ ∀ v : Vec n m, star v ⬝ᵥ v = 1 →
        b ≤ (star v ⬝ᵥ R.mulVec v).re ∧ (star v ⬝ᵥ R.mulVec v).re ≤ a) → IsSeparable R :=
  ratio_boundary hn hm hx (fun _ hp hr ht => ratio_singular hn hm hp hr ht)

end Kondra

end OpenQuantumProblem15
