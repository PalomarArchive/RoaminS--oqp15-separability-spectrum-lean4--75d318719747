module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanQuadratic

@[expose] public section

namespace OpenQuantumProblem15

namespace Fan

variable {l u v w r R a n : ℕ} {X Y Z : ℝ}

theorem frac_mono {x y z : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hz : 0 ≤ z) :
    x/(x+z) ≤ y/(y+z) := by
  apply (div_le_div_iff₀ (add_pos_of_pos_of_nonneg hx hz) (add_pos_of_pos_of_nonneg
    (hx.trans_le hxy) hz)).mpr
  linarith only [mul_le_mul_of_nonneg_right hxy hz]

theorem Bounds.fee_bound (b : Bounds l u v w r R a n X Y Z)
    (hp : 10000 < dn (bLow l R a n) (h-ceiling l u a n)) :
    let z := 1-X+val a-val n
    let B := 1/2-z*Z
    (859/1000)^2*((z*X-z*Z)*(Y-Z))/(B*(1/2-z*X))*(z/(z+val n)) ≤
      val (fee l u w r R a n) := by
  obtain ⟨hz,hl,hu,_,hx⟩ := b.bounds
  have hh : val (zLow u r a n) ≤ (1-X+val a-val n)*Z := val_lower_mul hl b.hr
  have he : val (h-ceiling l u a n) ≤ 1/2-(1-X+val a-val n)*X := by
    rw [val_sub b.hw'.le,val_half_unit]
    exact sub_le_sub_left hx _
  have hr : Y-Z ≤ val (w-r) := by linarith only [val_sub_cut w r,b.hw,b.hr]
  have h₁ := upper_quotient ((by decide : 0 < 10000).trans hp)
    (val_upper_mul (show (859/1000:ℝ)^2 ≤ val (sq 85900000) by
        rw [show (859/1000:ℝ)=val 85900000 by norm_num [val],pow_two]; exact val_up _ _)
      (val_upper_mul ((sub_le_sub hx hh).trans (val_sub_cut _ _)) hr (sub_nonneg.mpr b.hk))
      (mul_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left b.hd hz.le)) (sub_nonneg.mpr b.hk)))
    (val_lower_mul b.beta.1 he)
  let z := s-l+a-n
  have h₂ : 0 < val z := hz.trans_le hu
  have h₃ : 0 < z+n := by
    by_contra! h
    have e : z=0 := by omega
    rw [e,show val 0=0 by norm_num [val]] at h₂
    exact (lt_irrefl _) h₂
  refine le_trans (mul_le_mul h₁ (frac_mono hz hu (val_nonneg n))
    (div_nonneg hz.le (add_nonneg hz.le (val_nonneg _))) (val_nonneg _)) ?_
  rw [← mul_div_assoc,← val_add]
  exact upper_quotient h₃ (val_up _ _) le_rfl

theorem fee_identity {z X Z Y n d : ℝ} (hz : 0 < z) (hn : 0 ≤ n)
    (hB : 0 < 1/2-z*Z) (hX : z*X < 1/2)
    (hd : d^2=(X-Z)*Z*(Y-Z)) :
    let B := 1/2-z*Z
    (859/1000*(z*d/B))^2 =
    ((859/1000)^2*((z*X-z*Z)*(Y-Z))/(B*(1/2-z*X))*(z/(z+n))) *
      (Z*((z+n)*(1/2-z*X)/B)) := by
  have hh := sub_pos.mpr hX
  dsimp only
  generalize 1/2-z*X=W at hh ⊢
  generalize 1/2-z*Z=B at hB ⊢
  field_simp
  rw [hd]
  ring

end Fan
end OpenQuantumProblem15
