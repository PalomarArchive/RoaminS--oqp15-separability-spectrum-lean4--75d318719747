module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.ProductLimit

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Maximal
open PurityContact Compress
variable {n m : ℕ}

def Sized (H : State n m) (r : ℝ) :=
  H ∈ box n m ∧ r ∈ Set.Icc (0:ℝ) 1 ∧ ((∃ k l, ‖H k l‖ = 1) ∨ r = 1)

theorem normalize_pair {E : State n m} {u : ℝ} (hu : 0 ≤ u) (hn : E = 0 → u ≠ 0) :
    ∃ (q : ℝ) (H : State n m) (r : ℝ), 0 < q ∧ E = q • H ∧ u = q*r ∧ Sized H r := by
  by_cases he : E = 0
  · have hp := lt_of_le_of_ne hu (Ne.symm (hn he))
    exact ⟨u,0,1,hp,by rw [smul_zero,he],(mul_one u).symm,
      (by intro i _ j _; simp),⟨zero_le_one,le_rfl⟩,Or.inr rfl⟩
  obtain ⟨a,ha,hb,hc⟩ := normalize_entry he
  by_cases h : a*u ≤ 1
  · refine ⟨a⁻¹,a • E,a*u,inv_pos.mpr ha,?_,?_,hb,⟨mul_nonneg ha.le hu,h⟩,Or.inl hc⟩
    · rw [smul_smul,inv_mul_cancel₀ ha.ne',one_smul]
    · rw [← mul_assoc,inv_mul_cancel₀ ha.ne',one_mul]
  have hp : 0 < u := pos_of_mul_pos_right (lt_trans zero_lt_one (lt_of_not_ge h)) ha.le
  refine ⟨u,u⁻¹ • E,1,hp,?_,(mul_one u).symm,?_,⟨zero_le_one,le_rfl⟩,Or.inr rfl⟩
  · rw [smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  intro i _ j _
  have hi := hb i (Set.mem_univ _) j (Set.mem_univ _)
  rw [Metric.mem_closedBall,dist_zero_right,Matrix.smul_apply,norm_smul,
    Real.norm_of_nonneg ha.le] at hi
  rw [Metric.mem_closedBall,dist_zero_right,Matrix.smul_apply,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  exact (mul_le_mul_of_nonneg_right ((inv_le_iff_one_le_mul₀ hp).mpr
    (lt_of_not_ge h).le) (norm_nonneg _)).trans hi

theorem compact_sized : IsCompact {p : State n m × ℝ | Sized p.1 p.2} := by
  have hc : IsClosed {p : State n m × ℝ | ∃ k l, ‖p.1 k l‖ = 1} := by
    simp only [Set.ofPred_exists]
    exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
      isClosed_eq (continuous_fst.matrix_elem i j).norm continuous_const
  have he : IsClosed {p : State n m × ℝ | p.2 = 1} := isClosed_eq continuous_snd continuous_const
  have hd : {p : State n m × ℝ | Sized p.1 p.2} =
      (box n m ×ˢ Set.Icc (0:ℝ) 1) ∩
        ({p : State n m × ℝ | ∃ k l, ‖p.1 k l‖ = 1} ∪ {p | p.2 = 1}) := by
    ext p
    exact and_assoc.symm
  rw [hd]
  exact (compact_box.prod isCompact_Icc).inter_right (hc.union he)

end Maximal
end OpenQuantumProblem15
