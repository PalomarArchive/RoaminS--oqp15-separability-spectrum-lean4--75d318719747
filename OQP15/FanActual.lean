module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanEndpoint
public import OQP15.FanRoot

@[expose] public section

namespace OpenQuantumProblem15

namespace Fan
variable {l u v w r R a n j cap : ℕ} {X Y Z C ξ t : ℝ}

theorem actual_metric (b : Physical X Y Z l u v w r R) (hu : R ≤ u)
    (hc : 1/2 ≤ C) (hc' : C ≤ val p) (hC : val c ≤ C)
    (hξ : 0 ≤ ξ) (he : ξ ≤ 1-X+val a-val n)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hf : Blocked X Y Z C ξ t)
    (hm : metric l u v w r R a n j cap = true) :
    cap ≠ 0 ∧ t ≤ val (cap-1) := by
  rw [metric] at hm
  by_cases hj : j=0
  · subst j
    have hu' := mul_nonneg hξ ((val_nonneg _).trans b.hl)
    have hh := val_upper_mul (show 2*C ≤ val (2*p) by rw [val_double]; linarith) (b.joint he) hu'
    rw [← mul_assoc] at hh
    exact reach_cap hc hc' hC (by linarith [b.top]) b.mass
      (by rw [mul_assoc]; exact mul_nonneg (by linarith) hu')
      hh ht ht' hm hf.1
  have hn := Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp hj)
  rw [hn,Bool.cond_false] at hm
  simp only [Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at hm
  obtain ⟨⟨⟨⟨hg,hj'⟩,hk⟩,ha⟩,hh⟩ := hm
  have hJ := (val_lt hj').trans_le hC
  have hA := val_lower_mul hC (show val (c-j) ≤ C-val j by
    rw [val_sub hj'.le]; exact sub_le_sub_right hC _)
  obtain ⟨hk',hp,hg'⟩ := weight_ratio b hg hk
  obtain ⟨hs,hq,hb⟩ := bound_shift hc' hJ b.hu b.hd b.hr b.hR hu hξ (b.budget he) hA ha
  exact reach_cap hc hc' hC hp hg' hq hb ht ht' hh
    (hf.2 _ (b.mass.trans (val_mono hg)) hJ hk' hs)

end Fan
end OpenQuantumProblem15
