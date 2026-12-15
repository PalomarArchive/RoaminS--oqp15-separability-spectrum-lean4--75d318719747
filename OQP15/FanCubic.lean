module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanCeil

@[expose] public section

namespace OpenQuantumProblem15

namespace Fan

variable {l u v w r R a n : ℕ} {X Y Z : ℝ}

theorem cube_bound (b : Physical X Y Z l u v w r R) (hn : 0 < s-u+a-n) :
    (1-X+val a-val n)^2*X ≤ val (cubic l u a n) := by
  obtain ⟨hz,_,hh,_,hw⟩ := y_bounds b hn
  have hx := (val_nonneg _).trans b.hl
  let z := 1-X+val a-val n
  let L := val (s-l+a-n)
  have he : z+X=L+val l := by
    have hu := val_le_iff.mp (b.hl.trans b.hu)
    unfold z L
    rw [left_price (hu.trans b.cap) (by omega)]
    ring
  change z^2*X ≤ _
  unfold cubic
  cases h' : Nat.ble (s+a-n) (3*l)
  · rw [Bool.cond_false,pow_two,mul_assoc]
    exact val_upper_mul hh hw (mul_nonneg hz.le hx)
  · rw [Bool.cond_true]
    have h₃ := val_mono (Nat.ble_eq.mp h')
    rw [val_sub (show n ≤ s+a by omega),val_add,val_unit,show val (3*l)=3*val l by
      rw [show 3*l=l+l+l by omega,val_add,val_add]; ring] at h₃
    have hu : z ≤ 2*val l := by unfold z; linarith only [h₃,b.hl]
    have hs : z^2 ≤ (L+z)*val l := by
      have hh' : z ≤ L := hh
      linarith only [mul_le_mul_of_nonneg_left hu hz.le,
        mul_le_mul_of_nonneg_right hh' (val_nonneg l)]
    have hk : z^2*X ≤ L^2*val l := by
      have hh' : z ≤ L := hh
      linarith only [mul_nonneg (sub_nonneg.mpr hh') (sub_nonneg.mpr hs),
        congrArg (fun q => z^2*q) he]
    exact hk.trans (val_upper_mul (by rw [pow_two]; exact val_up _ _) le_rfl (val_nonneg _))

theorem radical {rad : ℕ} (b : Physical X Y Z l u v w r R)
    (h : s*up (parabola (ceilHalf (s-v)) (l-R) (u-r))
      (parabola (ceilHalf w) r R) ≤ rad*rad) :
    Real.sqrt ((X-Z)*(1-X-Y+Z)*(Z*(Y-Z))) ≤ val rad := by
  let i := parabola (ceilHalf (s-v)) (l-R) (u-r)
  let j := parabola (ceilHalf w) r R
  have hh : (s:ℝ)*(up i j:ℝ) ≤ (rad:ℝ)*rad := by exact_mod_cast h
  have he := val_upper_mul (ridge_d b.hl b.hu b.hv b.hr b.hR b.hd)
    (ridge_r b.hw b.hr b.hR) (mul_nonneg ((val_nonneg _).trans b.hr) (sub_nonneg.mpr b.hk))
  apply (Real.sqrt_le_iff).mpr
  refine ⟨val_nonneg _,he.trans ?_⟩
  change val (up i j) ≤ _
  unfold s at hh
  norm_num at hh
  unfold val
  linarith

end Fan
end OpenQuantumProblem15
