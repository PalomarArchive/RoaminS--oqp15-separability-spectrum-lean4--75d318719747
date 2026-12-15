module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanQuadratic

@[expose] public section

namespace OpenQuantumProblem15

namespace Fan

variable {l u v w r R a n T : ℕ} {X Y Z ν μ τ : ℝ}

theorem Bounds.minor (b : Bounds l u v w r R a n X Y Z)
    (hn : val n ≤ ν) (hm : 0 ≤ μ) (hcpl : X*ν=Y*μ) :
    1-Y-μ ≤ val (Fan.minor l v w n) := by
  have hh : val (lo (dn l n) w) ≤ μ := by
    have hu : 0 < w := lt_of_lt_of_le b.hv' (val_le_iff.mp (b.hv.trans b.hw))
    refine (val_lo _ _ hu).trans ((div_le_iff₀ (val_pos hu)).mpr ?_)
    linarith only [val_lower_mul b.hl hn,hcpl,mul_le_mul_of_nonneg_right b.hw hm]
  apply le_trans _ (val_sub_cut _ _)
  linarith only [hh,val_unit,val_sub_cut s v,b.hv]

theorem Bounds.col (b : Bounds l u v w r R a n X Y Z)
    (ht : 0 ≤ τ) (hT : τ ≤ val T)
    (hp : 50000 ≤ dn (sqLo (bLow l R a n)) v) :
    let z := 1-X+val a-val n
    z^2*(1/2+τ)*val (Fan.minor l v w n)*X/((1/2-z*Z)*val v) ≤
      val (colHi l u v w R a n T) := by
  have hB : sqLo (bLow l R a n) ≤ bLow l R a n := by
    have h₁ : val (bLow l R a n) ≤ 1/2 :=
      (val_mono (Nat.sub_le Fan.h _)).trans_eq val_half_unit
    apply val_le_iff.mp
    exact (val_sqLo _).trans (by nlinarith [val_nonneg (bLow l R a n)])
  have he : dn (sqLo (bLow l R a n)) v ≤ dn (bLow l R a n) v :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ hB)
  apply upper_quotient ((by decide : 0 < 50000).trans_le (hp.trans he))
  · rw [mul_right_comm _ _ X,mul_right_comm (_^2) _ X]
    exact val_upper_mul (val_upper_mul (cube_bound b.toPhysical b.hn)
      (by rw [val_add,val_half_unit]; linarith) (by linarith)) le_rfl (val_nonneg _)
  · exact val_lower_mul b.beta.1 le_rfl

end Fan
end OpenQuantumProblem15
