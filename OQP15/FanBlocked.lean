module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanExcess

@[expose] public section

namespace OpenQuantumProblem15

namespace Fan

def Denied (C G H t : ℝ) : Prop :=
  G+H < C → 1/4-C*H+(1-2*G)*t^2-G*(C-1/2-H/2+H*t) ≤ 0

def Blocked (X Y Z C ξ t : ℝ) : Prop :=
  Denied C ((1-X)/2) (2*C*ξ*X) t ∧
  ∀ a : ℝ, (1-X)/2 ≤ a → a < C → Y-Z < 2*a → ξ*Z < C*(C-a) →
    Denied C ((1-X-Y+Z)*a/(2*a-(Y-Z)))
      (ξ*(X-Z)*(C-a)/(C*(C-a)-ξ*Z)) t

theorem reach_cap {g j cap : ℕ} {C G H t : ℝ}
    (hc : 1/2 ≤ C) (hc' : C ≤ val p) (hC : val c ≤ C)
    (hg : 0 ≤ G) (hg' : G ≤ val g) (hj : 0 ≤ H) (hj' : H ≤ val j)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hb : bound g j cap = true) (hf : Denied C G H t) :
    cap ≠ 0 ∧ t ≤ val (cap-1) := by
  have hh := hb
  rw [bound,Bool.and_eq_true,Bool.and_eq_true] at hh
  have h := val_lt (Nat.blt_eq.mp hh.1.2)
  rw [val_add] at h
  exact failed_metric hc hc' hg hg' hj hj' ht ht' hb (hf (by linarith))

theorem val_double (i : ℕ) : val (2*i)=2*val i := by
  rw [two_mul,val_add,two_mul]

variable {l u v w r R a n : ℕ} {X Y Z C ξ t : ℝ}

theorem Physical.mass (b : Physical X Y Z l u v w r R) :
    (1-X)/2 ≤ val (ceilHalf (s-l)) := by
  linarith only [b.hl,val_unit,val_sub_cut s l,val_ceilHalf (s-l)]

theorem Physical.budget (b : Physical X Y Z l u v w r R)
    (hu : ξ ≤ 1-X+val a-val n) :
    ξ ≤ val (s-l+a-n) := by
  have he := val_sub_cut (s-l+a) n
  rw [val_add] at he
  linarith only [hu,he,val_sub_cut s l,b.hl,val_unit]

theorem Physical.joint (b : Physical X Y Z l u v w r R)
    (hu : ξ ≤ 1-X+val a-val n) :
    ξ*X ≤ val (near l u + up a u - dn n l) := by
  have hx := (val_nonneg _).trans b.hl
  have he := val_sub_cut (near l u+up a u) (dn n l)
  rw [val_add] at he
  linarith only [he,mul_le_mul_of_nonneg_right hu hx,near_upper b.hl b.hu,
    val_upper_mul (le_refl (val a)) b.hu hx,val_lower_mul (le_refl (val n)) b.hl]

end Fan
end OpenQuantumProblem15
