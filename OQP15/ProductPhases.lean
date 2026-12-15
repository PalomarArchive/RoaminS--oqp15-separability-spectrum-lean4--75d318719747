module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.ProductBounds

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Maximal
open PurityContact Compress Filter Topology
variable {n m : ℕ}

theorem four_phases (z : ℂ) (c : ℝ)
    (h : ∀ α : ℂ, α ≠ 0 → 2 * (star α / α * z).re ≤ c) :
    0 ≤ c ∧ (c = 0 → z = 0) := by
  have ha := h 1 one_ne_zero
  have hb := h Complex.I Complex.I_ne_zero
  have hc := h (1+Complex.I) (by intro e; have := congrArg Complex.re e; norm_num at this)
  have hd := h (1-Complex.I) (by intro e; have := congrArg Complex.re e; norm_num at this)
  have he : star Complex.I / Complex.I = -1 := by
    rw [div_eq_iff Complex.I_ne_zero,Complex.star_def,Complex.conj_I,neg_one_mul]
  have hf : star (1+Complex.I) / (1+Complex.I) = -Complex.I := by
    rw [div_eq_iff (by intro e; have := congrArg Complex.re e; norm_num at this :
        (1:ℂ)+Complex.I ≠ 0),star_add,star_one,Complex.star_def,Complex.conj_I]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hg : star (1-Complex.I) / (1-Complex.I) = Complex.I := by
    rw [div_eq_iff (by intro e; have := congrArg Complex.re e; norm_num at this :
        (1:ℂ)-Complex.I ≠ 0),star_sub,star_one,Complex.star_def,Complex.conj_I]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [he] at hb
  rw [hf] at hc
  rw [hg] at hd
  norm_num [Complex.mul_re] at ha hb hc hd
  exact ⟨by linarith,fun hz => Complex.ext (by rw [Complex.zero_re]; linarith)
    (by rw [Complex.zero_im]; linarith)⟩

theorem shrink {f : ℂ → ℝ} (hf : Continuous f) {z : ℂ}
    (h : ∀ α : ℂ, α ≠ 0 → 2 * (star α / α * z).re ≤ f α) :
    0 ≤ f 0 ∧ (f 0 = 0 → z = 0) := by
  apply four_phases
  intro α hα
  let g (i : ℕ) := 1 / ((i:ℝ)+1)
  have hg : Tendsto g atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto (fun i => (g i:ℂ) * α) atTop (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hg).mul
      (tendsto_const_nhds (x:=α))
  apply ge_of_tendsto (hf.continuousAt.tendsto.comp ht)
  refine Eventually.of_forall fun i => ?_
  have hn : (g i:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold g; positivity)
  have he := h _ (mul_ne_zero hn hα)
  have hh : star ((g i:ℂ) * α) / ((g i:ℂ) * α) = star α / α := by
    rw [star_mul,show star (g i:ℂ) = (g i:ℂ) by simp]
    field_simp
  rw [hh] at he
  exact he

end Maximal
end OpenQuantumProblem15
