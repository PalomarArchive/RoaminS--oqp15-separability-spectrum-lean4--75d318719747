module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanRidge

@[expose] public section

namespace OpenQuantumProblem15

namespace Fan

def Overlap (x y z v m : ℝ) : Prop :=
  m+x*v ≤ x*(1-x) ∧
  ∀ t : ℝ, 0 < t → m+(1+1/t)*z*v ≤
    max ((1+1/t)*z*(1-x)) ((1+t)*((x-z)*(1-x-y+z))+(1+1/t)*(z*(y-z)))

theorem overlap {x y z v m b : ℝ} (hz : 0 ≤ z)
    (hd : z ≤ x) (hb : 0 ≤ b) (hf : b ≤ 1-x-y+z)
    (hv : 0 ≤ 1-x-v-b)
    (hm : m ≤ (Real.sqrt ((x-z)*b)+Real.sqrt (z*(1-x-v-b)))^2) :
    Overlap x y z v m := by
  let a := Real.sqrt ((x-z)*b)
  let d := Real.sqrt (z*(1-x-v-b))
  have ha : a^2=(x-z)*b := Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hd) hb)
  have he : d^2=z*(1-x-v-b) := Real.sq_sqrt (mul_nonneg hz hv)
  change m ≤ (a+d)^2 at hm
  constructor
  · have h : (a*d)^2 ≤ (b*(1-x-v-b))*((x-z)*z) := by
      rw [mul_pow,ha,he]
      exact le_of_eq (by ring)
    have h' : (2*(a*d))^2 ≤ ((x-z)*(1-x-v-b)+z*b)^2 := by
      linarith only [h,sq_nonneg ((x-z)*(1-x-v-b)-z*b)]
    have hi := le_of_sq_le_sq h' (add_nonneg (mul_nonneg (sub_nonneg.mpr hd) hv) (mul_nonneg hz hb))
    linarith only [hm,ha,he,hi]
  · intro t ht
    have hh : 2*a*d ≤ t*a^2+(1/t)*d^2 := by
      apply le_of_mul_le_mul_left _ ht
      rw [mul_add,← mul_assoc t (1/t),mul_one_div_cancel ht.ne']
      linarith only [sq_nonneg (t*a-d)]
    rw [ha,he] at hh
    rcases le_total ((1+t)*(x-z)) ((1+1/t)*z) with h|h
    · exact le_max_of_le_left (by linarith only [hm,ha,he,hh,mul_le_mul_of_nonneg_right h hb])
    · exact le_max_of_le_right (by
        linarith only [hm,ha,he,hh,mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr h)])

theorem excess_inputs {l u v w r R t : ℕ} {X Y Z V M : ℝ}
    (hl : val l ≤ X) (hu : X ≤ val u) (hv : val v ≤ Y) (hw : Y ≤ val w)
    (hr : val r ≤ Z) (hR : Z ≤ val R) (hd : Z ≤ X) (hk : Z ≤ Y)
    (hf : 0 ≤ 1-X-Y+Z) (hX : X ≤ 1) (hm : Overlap X Y Z V M) :
    let b := bif Nat.beq t 0 then l else dn (s+lo s t) r
    let g := s+hi s t
    let df := parabola (ceilHalf (s-v)) (l-R) (u-r)
    let rk := parabola (ceilHalf w) r R
    let m := bif Nat.beq t 0 then near l u else
      big (up (up g R) (s-l)) (up (s+t) df + up g rk)
    ∃ B, val b ≤ B ∧ M+B*V ≤ val m := by
  dsimp only
  by_cases ht : t=0
  · subst t
    exact ⟨X,hl,hm.1.trans (near_upper hl hu)⟩
  have he : Nat.beq t 0=false := Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp ht)
  rw [he,Bool.cond_false,Bool.cond_false]
  have hp := Nat.pos_of_ne_zero ht
  have hj : 1+1/val t ≤ val (s+hi s t) := by
    rw [val_add,← val_unit]
    exact add_le_add le_rfl (val_hi _ _ hp)
  have hb : val (s+lo s t) ≤ 1+1/val t := by
    rw [val_add,← val_unit]
    exact add_le_add le_rfl (val_lo _ _ hp)
  have hz := (val_nonneg _).trans hr
  refine ⟨_,val_lower_mul hb hr,(hm.2 (val t) (val_pos hp)).trans ?_⟩
  rw [val_big,val_add]
  apply max_le_max
  · exact val_upper_mul (val_upper_mul hj hR hz)
      (le_trans (by linarith only [hl,val_unit]) (val_sub_cut s l)) (sub_nonneg.mpr hX)
  · apply add_le_add
    · exact val_upper_mul (by rw [val_add,val_unit]) (ridge_d hl hu hv hr hR hd)
        (mul_nonneg (sub_nonneg.mpr hd) hf)
    · exact val_upper_mul hj (ridge_r hw hr hR) (mul_nonneg hz (sub_nonneg.mpr hk))

end Fan
end OpenQuantumProblem15
