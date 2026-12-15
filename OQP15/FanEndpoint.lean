module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanRatio

@[expose] public section

namespace OpenQuantumProblem15

namespace Fan
variable {u r R z A j : ℕ} {X Z C ξ : ℝ}

theorem shift_endpoint {i : ℕ}
    (hc : C ≤ val p) (hj : val j < C) (ht : val i ≤ val u)
    (hi : up z i < A) :
    val z*(val u-val i)*(C-val j)/(val A-val z*val i) ≤
      val (Fan.hi (up (up z (u-i)) (p-j)) (A-up z i)) := by
  refine upper_quotient (Nat.sub_pos_of_lt hi) ?_ ?_
  · exact val_upper_mul (val_upper_mul le_rfl (val_sub_cut u i) (sub_nonneg.mpr ht))
      ((sub_le_sub_right hc _).trans (val_sub_cut _ _)) (sub_pos.mpr hj).le
  · rw [val_sub hi.le]
    exact sub_le_sub_left (val_up _ _) _

theorem up_mono {a b d : ℕ} (h : a ≤ b) : up d a ≤ up d b :=
  Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)

theorem bound_shift
    (hc : C ≤ val p) (hj : val j < C)
    (hx : X ≤ val u) (hd : Z ≤ X) (hr : val r ≤ Z) (hR : Z ≤ val R)
    (ht : R ≤ u) (hξ : 0 ≤ ξ) (hu : ξ ≤ val z)
    (ha : val A ≤ C*(C-val j)) (hk : up z R < A) :
    let i := bif Nat.ble (up z u) A then r else R
    ξ*Z < C*(C-val j) ∧ 0 ≤ ξ*(X-Z)*(C-val j)/(C*(C-val j)-ξ*Z) ∧
    ξ*(X-Z)*(C-val j)/(C*(C-val j)-ξ*Z) ≤
      val (hi (up (up z (u-i)) (p-j)) (A-up z i)) := by
  have hz := val_nonneg z
  have he := (val_up z R).trans_lt (val_lt hk)
  have he' := (mul_le_mul_of_nonneg_left hR hz).trans_lt he
  obtain ⟨hl,hh,hq⟩ := fraction_change hξ hu hx hd ((val_nonneg _).trans hr) hj ha he'
  refine ⟨hl,hh,hq.trans ?_⟩
  by_cases hb : up z u ≤ A
  · rw [Nat.ble_eq.mpr hb,Bool.cond_true]
    have hi := lt_of_le_of_lt (up_mono (d:=z) (val_le_iff.mp (hr.trans hR))) hk
    refine le_trans (fraction_endpoint hz hj he' ((val_up _ _).trans_lt (val_lt hi)) ?_)
      (shift_endpoint hc hj ((hr.trans hd).trans hx) hi)
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ((val_up _ _).trans (val_mono hb)))
      (sub_nonpos.mpr hr)
  · rw [Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp hb),Bool.cond_false]
    refine le_trans (fraction_endpoint hz hj he' he ?_) (shift_endpoint hc hj (val_mono ht) hk)
    have hm : val A ≤ val z*val u := by
      have hh : A < (z*u+99999999)/100000000 := lt_of_not_ge hb
      have h := (Nat.le_div_iff_mul_le (by decide : 0 < 100000000)).mp (show A+1 ≤ (z*u+99999999)/100000000 from hh)
      rw [Nat.add_mul,one_mul] at h
      have k : A*100000000 ≤ z*u := Nat.le_of_add_le_add_right (h.trans
        (Nat.add_le_add_left (by decide : 99999999 ≤ 100000000) _))
      have k' : (A:ℝ)*100000000 ≤ (z:ℝ)*u := by exact_mod_cast k
      unfold val
      linarith
    exact mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hR)

end Fan
end OpenQuantumProblem15
