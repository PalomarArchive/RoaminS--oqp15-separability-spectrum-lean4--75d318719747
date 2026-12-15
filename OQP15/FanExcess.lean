module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanOverlap

@[expose] public section

namespace OpenQuantumProblem15

namespace Fan

structure Physical (X Y Z : ℝ) (l u v w r R : ℕ) : Prop where
  hl : val l ≤ X
  hu : X ≤ val u
  hv : val v ≤ Y
  hw : Y ≤ val w
  hr : val r ≤ Z
  hR : Z ≤ val R
  cap : u ≤ s
  cap' : w ≤ s
  hd : Z ≤ X
  hk : Z ≤ Y
  hf : 0 ≤ 1-X-Y+Z

variable {l u v w r R a t i j : ℕ} {X Y Z C V M θ : ℝ}

theorem Physical.swapped (p : Physical X Y Z l u v w r R) :
    Physical Y X Z v w l u r R :=
  ⟨p.hv,p.hw,p.hl,p.hu,p.hr,p.hR,p.cap',p.cap,p.hk,p.hd,by linarith [p.hf]⟩

theorem Physical.top (p : Physical X Y Z l u v w r R) : X ≤ 1 :=
  p.hu.trans ((val_mono p.cap).trans val_unit.le)

theorem val_le_iff {a b : ℕ} : val a ≤ val b ↔ a ≤ b := by
  constructor
  · intro h
    exact le_of_not_gt fun he => (not_lt.mpr h) (val_lt he)
  · exact val_mono

theorem actual_loss (p : Physical X Y Z l u v w r R)
    (hc : val c ≤ C) (hC : 0 < C) (hc2 : C^2=1/2)
    (hv : 0 ≤ V) (ht : 0 ≤ θ)
    (hm : Overlap X Y Z V M)
    (hb : 0 ≤ 1-X-C*θ)
    (hr : C*(1+θ) ≤ 1-X-V+(1-X-C*θ)*M/(C^2-(1-X)*X))
    (h : loss l u v w r R a t i j = true) :
    V*θ ≤ val a := by
  have hD : 0 < C^2-(1-X)*X := by linarith only [hc2,sq_nonneg (1/2-X)]
  have hl : l ≤ s := val_le_iff.mp (p.hl.trans (p.top.trans val_unit.ge))
  obtain ⟨b,hb',hm'⟩ := excess_inputs (t:=t) p.hl p.hu p.hv p.hw p.hr p.hR p.hd p.hk p.hf p.top hm
  rw [loss] at h
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at h
  have ha := Nat.ble_eq.mp h.1.1.2
  refine loss_bound hc hC (sub_nonneg.mpr p.top) (q:=s-l) (Q:=s-u) ?_ ?_ hD
    ha ?_ (B:=Fan.h-small (dn l (s-l)) (dn u (s-u))) ?_ hb' ht hv hb hm' hr h.2
  · rw [val_sub hl,val_unit]
    exact sub_le_sub_left p.hl _
  · rw [val_sub p.cap,val_unit]
    exact sub_le_sub_left p.hu _
  · exact val_chop hD.le (by linarith only [near_upper p.hl p.hu,hc2,val_half_unit])
  · apply le_trans _ (val_sub_cut _ _)
    linarith only [hc2,val_half_unit,endpoint_low p.hl p.hu p.cap]

end Fan
end OpenQuantumProblem15
