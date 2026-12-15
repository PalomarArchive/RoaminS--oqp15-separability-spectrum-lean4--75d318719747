module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanRight

@[expose] public section

namespace OpenQuantumProblem15

namespace Fan
open OrbitSOS

theorem real_right {l u v w r R z Z zw rad t : ℕ} {C x y h₀ ξ D : ℝ}
    (b : Physical x y h₀ l u v w r R)
    (hc : 1/2 ≤ C) (hc' : val c ≤ C) (hp : C ≤ val p)
    (hz : 0 ≤ ξ) (hu : ξ ≤ val z) (hl : val Z ≤ ξ)
    (hw : ξ*x ≤ val zw) (hd : 0 ≤ D) (he : D ≤ val rad)
    (hb : 0 < 1/2-ξ*h₀) (h : 0 < right l u v w r R z Z zw rad t) :
    val (right l u v w r R z Z zw rad t) ≤
      (C+1/2+val t)*(joint C x ξ h₀ (y-h₀) D (val t)/(1/2-ξ*h₀)) := by
  let m := up p (Fan.h-t)+2*up z R
  have hr := (val_nonneg _).trans b.hr
  have hk : y-h₀ ≤ 1 := by linarith only [b.swapped.top,hr]
  have h₀' := val_lower_mul hl b.hr
  have h₁ := val_upper_mul hu b.hR hr
  have hl' : val (v-R) ≤ y-h₀ := val_chop (sub_nonneg.mpr b.hk) (by linarith [b.hv,b.hR])
  have hu' : y-h₀ ≤ val (w-r) := by linarith only [val_sub_cut w r,b.hw,b.hr]
  have hm : C*(1/2-val t)+2*(ξ*h₀) ≤ val m := by
    unfold m
    rw [val_add,val_double]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left h₁ (by norm_num))
    rcases le_total (val t) (1/2) with ht|ht
    · exact val_upper_mul hp (by rw [← val_half_unit]; exact val_sub_cut _ _) (sub_nonneg.mpr ht)
    · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ C) (sub_nonpos.mpr ht)).trans
        (val_nonneg _)
  have hj := cost_joint hc hk (sub_nonneg.mpr b.hk) b.hu hw h₀' h₁ (mul_nonneg hz hr) hm
    (val_upper_mul hu he hd)
  refine unclip h ?_ ?_ hb ?_
  · rw [val_add,val_add,val_half_unit]
    linarith only [hc']
  · linarith only [val_sub_cut Fan.h (dn Z r),val_half_unit,h₀']
  · refine le_trans ?_ hj
    have hh := signed_min (2*t) u (dn Z r) (up z R) (h₀'.trans h₁)
    rw [val_double] at hh
    have hy := lowerTerm zw m (v-R) (w-r) _ hl' hu'
    simp only [val_add,val_double]
    linarith only [hh,hy,hc',val_half l,b.hl,val_upper_mul hp le_rfl (val_nonneg zw)]

end Fan
end OpenQuantumProblem15
