module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanExtract

@[expose] public section

namespace OpenQuantumProblem15

namespace Fan

variable {l u v w r R a n N : ℕ} {X Y Z ν C : ℝ}

theorem Bounds.eta (b : Bounds l u v w r R a n X Y Z) :
    val (etaMin l u v w r R a n) ≤
      2*val (bLow l R a n)*(val (Fan.minor l v w n)*val u)/(val v*(val u-val r)^2) := by
  have hh : val r < val u := b.hr.trans_lt (b.d.trans_le b.hu)
  apply lo_real
  · rw [← val_double]
    exact val_lower_mul le_rfl (val_dn _ _)
  · refine (mul_le_mul_of_nonneg_left ?_ (val_nonneg v)).trans (val_up _ _)
    rw [← val_sub (val_le_iff.mp hh.le),pow_two]
    exact val_up _ _
  · exact mul_pos (val_pos b.hv') (sq_pos_of_pos (sub_pos.mpr hh))

theorem Bounds.hmin (b : Bounds l u v w r R a n X Y Z)
    (hc : val c ≤ C) (hν : ν ≤ val N) (hz : 0 ≤ 1-X+val a-ν)
    (hn : val n ≤ ν) :
    val (hMin l u R a N) ≤ C*(1-X+val a-ν)*(X-Z)/(1/2-(1-X+val a-ν)*Z) := by
  have hh : val (s-u+a-N) ≤ 1-X+val a-ν := by
    refine val_chop hz ?_
    rw [val_add,val_sub b.cap,val_unit]
    linarith only [hν,b.hu]
  apply lo_real
  · rw [mul_assoc]
    exact val_lower_mul hc (val_lower_mul hh (val_chop (sub_nonneg.mpr b.hd)
      (by linarith only [b.hR,b.hl])))
  · rw [val_half_unit]
    linarith only [mul_nonneg hz b.z]
  · linarith only [b.beta.2.2.1,mul_le_mul_of_nonneg_right hn b.z]

end Fan
end OpenQuantumProblem15
