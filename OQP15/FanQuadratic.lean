module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanRhs
public import OQP15.FanTransfer

@[expose] public section

namespace OpenQuantumProblem15

namespace Fan

def xLo (l u R r a n : ℕ) := lo (dn (l-R) n) (s-2*zLow u r a n)
def xHi (l u R r a n N : ℕ) := hi (up (u-r) N) (2*bLow l R a n)
def alphaHi (l v R t : ℕ) := up (s+R-l-v) (s-4*sqLo t)
def minor (l v w n : ℕ) := s-v-lo (dn l n) w
def colHi (l u v w R a n T : ℕ) :=
  hi (up (up (cubic l u a n) (h+T)) (minor l v w n)) (dn (bLow l R a n) v)
def fee (l u w r R a n : ℕ) :=
  let z := s-l+a-n
  let zw := ceiling l u a n
  let cost := hi (up (sq 85900000) (up (zw-zLow u r a n) (w-r)))
    (dn (bLow l R a n) (h-zw))
  hi (up cost z) (z+n)

variable {l u v w r R a n N t T : ℕ} {X Y Z ν τ : ℝ}

theorem sq_range (ht : val t ≤ τ) (hT : τ ≤ val T) : val (sqLo t) ≤ τ^2 ∧ τ^2 ≤ val (sq T) :=
  ⟨(val_sqLo _).trans (pow_le_pow_left₀ (val_nonneg _) ht 2),
    (pow_le_pow_left₀ ((val_nonneg _).trans ht) hT 2).trans (by rw [pow_two]; exact val_up _ _)⟩

theorem Bounds.x_range (b : Bounds l u v w r R a n X Y Z) (hn : val n ≤ ν) (hN : ν ≤ val N) :
    let B := 1/2-(1-X+val a-val n)*Z
    val (xLo l u R r a n) ≤ (X-Z)*ν/(2*B) ∧ (X-Z)*ν/(2*B) ≤ val (xHi l u R r a n N) := by
  obtain ⟨hl,_,hp,_⟩ := b.beta
  have hh := val_lower_mul b.bounds.2.1 b.hr
  constructor
  · apply lo_real _ _ (by linarith only [hp])
    · exact val_lower_mul (val_chop (sub_nonneg.mpr b.d.le) (by linarith [b.hl,b.hR])) hn
    · apply le_trans _ (val_sub_cut _ _)
      rw [val_unit,val_double,zLow]
      linarith only [hh]
  · apply upper_quotient (Nat.mul_pos (by decide : 0 < 2) b.hb)
    · exact val_upper_mul (by linarith only [val_sub_cut u r,b.hu,b.hr]) hN
        ((val_nonneg _).trans hn)
    · rw [val_double]
      linarith only [hl]

theorem Bounds.alpha (b : Bounds l u v w r R a n X Y Z)
    (ht : val t ≤ τ) (hτ : τ ≤ 1/2) :
    (1-X-Y+Z)*(1-4*τ^2) ≤ val (alphaHi l v R t) := by
  apply val_upper_mul
  · have hh := val_sub_cut (s+R) l
    rw [val_add,val_unit] at hh
    linarith only [val_sub_cut (s+R-l) v,b.hl,b.hv,b.hR,hh]
  · apply le_trans _ (val_sub_cut _ _)
    have h₁ := (val_sqLo t).trans (pow_le_pow_left₀ (val_nonneg _) ht 2)
    rw [val_unit,show val (4*sqLo t)=4*val (sqLo t) by
      rw [show 4*sqLo t=2*(2*sqLo t) by ring,val_double,val_double]; ring]
    linarith
  · nlinarith [(val_nonneg _).trans ht]

end Fan
end OpenQuantumProblem15
