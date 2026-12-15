module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanMetric

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Fan

theorem metric_relax {C g G j H t P A : ℝ} (hc : 1/2 ≤ C)
    (hg : 0 ≤ g) (hg' : g ≤ G) (hg'' : G ≤ 1/2)
    (hj : 0 ≤ j) (hj' : j ≤ H) (ht : 0 ≤ t) (hp : C ≤ P)
    (ha : 0 ≤ A) (ha' : P-1/2-H/2 ≤ A)
    (h : 1/4-C*j+(1-2*g)*t^2-g*(C-1/2-j/2+j*t) ≤ 0) :
    1/4+(1-2*G)*t^2 ≤ P*H+G*A+G*H*t := by
  have hH := hj.trans hj'
  have hu : 0 ≤ C-g/2+g*t := by linarith [mul_nonneg hg ht]
  linarith only [h,mul_nonneg (sub_nonneg.mpr hj') hu,
    mul_nonneg (sub_nonneg.mpr hp) hH,mul_le_mul_of_nonneg_left hp hg,
    mul_le_mul_of_nonneg_left ha' hg,
    mul_nonneg (sub_nonneg.mpr hg') (add_nonneg ha (mul_nonneg hH ht)),
    mul_nonneg (sub_nonneg.mpr hg') (sq_nonneg t)]

theorem val_half (j : ℕ) : val (j/2) ≤ val j/2 := by
  have h : j/2*2 ≤ j := Nat.div_mul_le_self j 2
  have he : ((j/2:ℕ):ℝ)*2 ≤ j := by exact_mod_cast h
  unfold val
  linarith

theorem val_sub_cut (i j : ℕ) : val i-val j ≤ val (i-j) := by
  rcases le_total j i with h|h
  · exact (val_sub h).symm.le
  · exact (sub_nonpos.mpr (val_mono h)).trans (val_nonneg _)

theorem failed_metric {g j cap : ℕ} {C G H t : ℝ}
    (hc : 1/2 ≤ C) (hc' : C ≤ val p)
    (hg : 0 ≤ G) (hg' : G ≤ val g) (hj : 0 ≤ H) (hj' : H ≤ val j)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hb : bound g j cap = true)
    (hf : 1/4-C*H+(1-2*G)*t^2-G*(C-1/2-H/2+H*t) ≤ 0) :
    cap ≠ 0 ∧ t ≤ val (cap-1) := by
  have hh := hb
  rw [bound] at hh
  simp only [Bool.and_eq_true,Nat.ble_eq] at hh
  have hgh := hh.1.1
  have he : val h=1/2 := by norm_num [val,h]
  have ha : val p-1/2-val j/2 ≤ val (p-h-j/2) := by
    linarith only [val_sub_cut p h,val_sub_cut (p-h) (j/2),val_half j,he]
  have hl := metric_relax hc hg hg' ((val_mono hgh).trans he.le) hj hj' ht hc'
    (val_nonneg _) ha hf
  have hgs : 2*g ≤ s := by unfold h at hgh; unfold s; omega
  have hu : val (s-2*g)=1-2*val g := by
    rw [val_sub hgs,two_mul,val_add]
    rw [show val s=1 by norm_num [val,s],two_mul]
  have hm : val 25000000+val (s-2*g)*t^2 ≤
      val (up p j + up g (p-h-j/2))+val (up g j)*t := by
    rw [hu,val_add,show val 25000000=1/4 by norm_num [val]]
    linarith only [hl,val_up p j,val_up g (p-h-j/2),mul_le_mul_of_nonneg_right (val_up g j) ht]
  apply real_bound ht' hb
  unfold val at hm
  linarith only [hm]

end Fan
end OpenQuantumProblem15
