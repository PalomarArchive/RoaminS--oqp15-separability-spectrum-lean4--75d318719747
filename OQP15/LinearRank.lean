module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.PhaseData
public import OQP15.PhaseColumns

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace RankThree

open Finset
theorem linear_small {W R K : Big} {c : ℝ} (hd : IsDensityMatrix R)
    (ha : IsAbsolutelyPPT R) (hw : IsProductPositive W) (hk : K.PosSemidef)
    (he : W = (c:ℂ) • 1 - K)
    (hrank : Module.finrank ℂ (LinearMap.range K.mulVecLin) ≤ 3) :
    0 ≤ (W * R).trace.re := by
  have hw0 : 0 ≤ W.trace.re := GurvitsBarnum.Witness.trace_re_nonneg_of_blockPositive
    (fun _ hφ h1 => GurvitsBarnum.contractionBound_of_isPositiveMap hφ h1) hw.1 hw.2
  have hk0 := (Complex.nonneg_iff.mp hk.trace_nonneg).1
  rw [he,trace_sub,trace_smul,trace_one] at hw0
  norm_num [Complex.mul_re] at hw0
  have hc : 0 ≤ c := by linarith
  have htr : (W*R).trace.re = c - (K*R).trace.re := by
    rw [he,sub_mul,Matrix.smul_mul,one_mul,trace_sub,trace_smul,hd.2]
    simp
  rw [htr]
  rcases hc.eq_or_lt with hc|hc
  · subst c
    have hz : K = 0 := hk.trace_eq_zero_iff.mp (by
      apply Complex.ext
      · simp; linarith
      · exact (Complex.nonneg_iff.mp hk.trace_nonneg).2.symm)
    simp [hz]
  obtain ⟨T,S,d,hd',ha',hs,hp,ht,hq,hkr,V,hv,hk'⟩ :=
    spectral_data hk hd ha hrank (by decide)
  obtain ⟨f,hf,ho,hf'⟩ := order_set hs d
  have hb : IsProductPositive ((c:ℂ) • (1:Big) - K) := by rwa [← he]
  obtain ⟨X,hX⟩ := build_frame hv hk' hb hc hp f hf
  let k := fun i => d (f i)/c
  have hm := Design.moment hk hb
  norm_num at hm
  have hcs := sq_sum_le_card_mul_sum_sq (s:=S) (f:=d)
  rw [hs,← ht,← hq] at hcs
  norm_num at hcs
  have hsum : K.trace.re ≤ 6*c := by
    rcases hk0.eq_or_lt with h|h
    · linarith
    · apply le_of_mul_le_mul_left _ h
      linarith only [hm,hcs]
  have hk1 : k 0 + k 1 + k 2 ≤ 6 := by
    rw [ht,hf' d] at hsum
    norm_num [Fin.sum_univ_succ] at hsum
    unfold k
    rw [← add_div,← add_div,div_le_iff₀ hc]
    linarith only [hsum]
  have hl : Antitone k := fun _ _ h => div_le_div_of_nonneg_right (ho h) hc.le
  have hh := estimate hd' ha' hX (fun i => div_nonneg (hp _) hc.le) hl hk1 f hf
  simp only [div_mul_eq_mul_div,← Finset.sum_div] at hh
  rw [hkr,hf' (fun i => d i*(T i i).re)]
  exact sub_nonneg.mpr (by simpa using (div_le_iff₀ hc).mp hh)

end RankThree

theorem appt_witness_nonneg_of_defect_rank_le_max {N M : ℕ} (hN : 3 ≤ N) (hNM : N ≤ M)
    {W ρ K : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ} {c : ℝ}
    (hρ : IsDensityMatrix ρ) (hAPPT : IsAbsolutelyPPT ρ)
    (hW : IsProductPositive W) (hK : K.PosSemidef)
    (hdecomp : W = (c : ℂ) • 1 - K)
    (hrank : Module.finrank ℂ (LinearMap.range K.mulVecLin) ≤ M) :
    0 ≤ (W * ρ).trace.re := by
  rcases lt_or_ge M 4 with h|h
  · have hn : N = 3 := by omega
    have hm : M = 3 := by omega
    subst N M
    exact RankThree.linear_small hρ hAPPT hW hK hdecomp hrank
  · exact SpectrumTest.linear_large hN hNM h hρ hAPPT hW hK hdecomp hrank

end OpenQuantumProblem15
