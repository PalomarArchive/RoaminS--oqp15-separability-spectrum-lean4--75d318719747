module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.SpectrumAssembly
public import OQP15.Dimension

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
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
    0 ≤ (W * ρ).trace.re := by
  have hn : 3 ≤ N := by omega
  have hq : SpectrumTest.Q p ≤ r := hqp
  have hr0 : 0 < r := lt_of_lt_of_le (by decide : 0 < SpectrumTest.Q 4)
    ((SpectrumTest.Q_mono hp4).trans hq)
  have he : SpectrumTest.Q (p+1) = p*(p+1)/2 := by
    rw [SpectrumTest.Q,Nat.add_sub_cancel,Nat.mul_comm]
  have ht : r + SpectrumTest.Q (p+1) ≤ N*M := by
    have hh := SpectrumTest.Q_mono (Nat.succ_le_succ hp4)
    rw [show SpectrumTest.Q 5 = 10 by rfl,he] at hh
    rw [he]
    omega
  apply Design.of_budget hn hNM hr0 h2r _ hρ hAPPT hW hK hdecomp hrank
  refine SpectrumTest.assemble hNM (by omega : 3 ≤ p) hpn hq ht ?_
  intro x hg hx
  exact (mul_le_mul_of_nonneg_left (SpectrumTest.score hp4 hq hx hg)
    (Nat.cast_nonneg r)).trans hbudget

namespace SpectrumTest

open Finset

theorem linear_score {r : ℕ} (hr : 4 ≤ r) (x : ℕ → ℝ) (g : Good r x)
    (ht : Tests r 3 x) : (r:ℝ)*(∑ i ∈ range r, x i^2) ≤ (r:ℝ)^2 := by
  have hh := ht 3 le_rfl (Equiv.refl _) (by simp)
  have he := Bounds.three_test (x 0) (x 1) (x 2) (g.1 _ (by omega))
    (g.1 _ (by omega)) (g.1 _ (by omega)) (by
      intro a b c
      have h := hh ![a,b,c]
      norm_num [Fin.sum_univ_succ,Q] at h
      linarith only [h])
  obtain ⟨hl,hu⟩ := Bounds.top_four _ _ _ (x 3) (g.1 _ (by omega))
    (g.2 _ _ (by decide) (by omega)) (g.2 _ _ (by decide) (by omega))
    (g.2 _ _ (by decide) (by omega)) he
  have hf : (∑ i ∈ range 4, x i^2) ≤ 4 := by simpa [sum_range_succ] using hl
  have hb (i : ℕ) (hi : i ∈ range (r-4)) : x (4+i)^2 ≤ 1 := by
    rw [mem_range] at hi
    have h := (g.2 3 (4+i) (by omega) (by omega)).trans hu
    nlinarith [g.1 (4+i) (by omega)]
  have hs := sum_le_sum hb
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_sub hr] at hs
  have heq := sum_range_add (fun i => x i^2) 4 (r-4)
  rw [Nat.add_sub_of_le hr] at heq
  rw [pow_two (r:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [heq]
  norm_num at hs
  linarith

theorem linear_large {N M : ℕ} (hN : 3 ≤ N) (hNM : N ≤ M) (hM : 4 ≤ M)
    {W ρ K : PurityContact.State N M} {c : ℝ}
    (hρ : IsDensityMatrix ρ) (hAPPT : IsAbsolutelyPPT ρ)
    (hW : IsProductPositive W) (hK : K.PosSemidef)
    (hdecomp : W = (c : ℂ) • 1 - K)
    (hrank : Module.finrank ℂ (LinearMap.range K.mulVecLin) ≤ M) :
    0 ≤ (W * ρ).trace.re := by
  have hd : M + Q (3+1) ≤ N*M := by
    rw [show Q (3+1) = 6 by rfl]
    nlinarith
  have hq : Q 3 ≤ M := by rw [show Q 3 = 3 by rfl]; omega
  have hb := assemble hNM le_rfl hN hq hd (linear_score hM)
  exact Design.of_budget hN hNM (by omega) (Nat.mul_le_mul_right M (by omega))
    hb hρ hAPPT hW hK hdecomp hrank

end SpectrumTest
end OpenQuantumProblem15
