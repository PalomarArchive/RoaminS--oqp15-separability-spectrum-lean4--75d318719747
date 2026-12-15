module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanCubic
public import OQP15.FanRealRight

@[expose] public section

namespace OpenQuantumProblem15

namespace Fan

def bLow (l R a n : ℕ) := h-up (s-l+a-n) R
def zLow (u r a n : ℕ) := dn (s-u+a-n) r
def mixed (l u a n : ℕ) := small (dn l (s-l+a-n)) (dn u (s-u+a-n))
def gainL (l u r a n : ℕ) :=
  dn r (lo (dn (s-u+a-n+n) (h-ceiling l u a n)) (h-zLow u r a n))
def gainH (l u R a n : ℕ) :=
  up R (hi (up (s-l+a-n+n) (h-mixed l u a n)) (bLow l R a n))
def baseL (l u r a n : ℕ) := sqLo (gap l u)+gainL l u r a n-up a u

structure Bounds (l u v w r R a n : ℕ) (X Y Z : ℝ) extends Physical X Y Z l u v w r R where
  hn : 0 < s-u+a-n
  hb : 0 < bLow l R a n
  hw' : ceiling l u a n < h
  hd' : R < l
  hv' : 0 < v

variable {l u v w r R a n : ℕ} {X Y Z : ℝ}

theorem Bounds.bounds (b : Bounds l u v w r R a n X Y Z) :
    let z := 1-X+val a-val n
    0 < z ∧ val (s-u+a-n) ≤ z ∧ z ≤ val (s-l+a-n) ∧
    val (mixed l u a n) ≤ X*z ∧ z*X ≤ val (ceiling l u a n) :=
  y_bounds b.toPhysical b.hn

theorem Bounds.d (b : Bounds l u v w r R a n X Y Z) : Z < X :=
  b.hR.trans_lt ((val_lt b.hd').trans_le b.hl)

theorem Bounds.y (b : Bounds l u v w r R a n X Y Z) : 0 < Y :=
  (val_pos b.hv').trans_le b.hv

theorem Bounds.z (b : Bounds l u v w r R a n X Y Z) : 0 ≤ Z :=
  (val_nonneg _).trans b.hr

theorem Bounds.beta (b : Bounds l u v w r R a n X Y Z) :
    let z := 1-X+val a-val n
    val (bLow l R a n) ≤ 1/2-z*Z ∧ 1/2-z*Z ≤ val (h-zLow u r a n) ∧
    0 < 1/2-z*Z ∧ z*X < 1/2 := by
  obtain ⟨_,hl,hu,_,hx⟩ := b.bounds
  have hh : up (s-l+a-n) R ≤ h := by have := b.hb; unfold bLow at this; omega
  have he : val (bLow l R a n) ≤ 1/2-(1-X+val a-val n)*Z := by
    rw [bLow,val_sub hh,val_half_unit]
    exact sub_le_sub_left (val_upper_mul hu b.hR b.z) _
  refine ⟨he,?_,(val_pos b.hb).trans_le he,(hx.trans_lt (val_lt b.hw')).trans_eq val_half_unit⟩
  rw [← val_half_unit]
  exact (sub_le_sub_left (val_lower_mul hl b.hr) _).trans (val_sub_cut _ _)

end Fan
end OpenQuantumProblem15
