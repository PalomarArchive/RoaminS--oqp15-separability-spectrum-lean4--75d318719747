module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanGains

@[expose] public section

namespace OpenQuantumProblem15

namespace Fan
open OrbitSOS

def side (l u v w r R a n rad t : ℕ) :=
  right l u v w r R (s-l+a-n) (s-u+a-n) (ceiling l u a n) rad t

def rhs (l u v w r R a n rad t T : ℕ) :=
  small (side l u v w r R a n rad t) (side l u v w r R a n rad T)

variable {l u v w r R a n rad t T : ℕ} {X Y Z C F d τ : ℝ}

theorem Bounds.fac (b : Bounds l u v w r R a n X Y Z) (hp : C ≤ val p)
    (h : hi (up p (w-r)) (bLow l R a n) < 2*s) :
    0 < 2-C*(Y-Z)/(1/2-(1-X+val a-val n)*Z) := by
  have hh := val_lt h
  rw [val_double,val_unit,mul_one] at hh
  have he : Y-Z ≤ val (w-r) := by linarith only [b.hw,b.hr,val_sub_cut w r]
  apply sub_pos.mpr
  exact lt_of_le_of_lt (upper_quotient b.hb (val_upper_mul hp he (sub_nonneg.mpr b.hk))
    b.beta.1) hh

theorem Bounds.joint (b : Bounds l u v w r R a n X Y Z)
    (hc : 1/2 ≤ C) (hc' : val c ≤ C) (hp : C ≤ val p) (hc2 : 2*C^2=1)
    (hd : d^2=(X-Z)*Z*(Y-Z)) (hF : F^2=1-X-(Y-Z))
    (h₀ : 0 ≤ d*F) (hD : d*F ≤ val rad) (h : 0 < side l u v w r R a n rad t) :
    let z := 1-X+val a-val n
    let B := 1/2-z*Z
    val (side l u v w r R a n rad t) ≤
      lowerR C (C*z*(X-Z)/B) B (Y-Z) F (z*d/B) (val t) := by
  obtain ⟨hz,hl,hu,_,hx⟩ := b.bounds
  have hb := b.beta.2.2.1
  dsimp only
  rw [joint_identity hc2 hF hd rfl hb]
  exact real_right b.toPhysical hc hc' hp hz.le hu hl hx h₀ hD hb h

theorem Bounds.real_rhs (b : Bounds l u v w r R a n X Y Z)
    (hc : 1/2 ≤ C) (hc' : val c ≤ C) (hp : C ≤ val p) (hc2 : 2*C^2=1)
    (hd : d^2=(X-Z)*Z*(Y-Z)) (hF : F^2=1-X-(Y-Z))
    (h₀ : 0 ≤ d*F) (hD : d*F ≤ val rad)
    (hf : hi (up p (w-r)) (bLow l R a n) < 2*s)
    (ht : val t ≤ τ) (hT : τ ≤ val T)
    (h : 0 < rhs l u v w r R a n rad t T) :
    let z := 1-X+val a-val n
    let B := 1/2-z*Z
    val (rhs l u v w r R a n rad t T) ≤
      lowerR C (C*z*(X-Z)/B) B (Y-Z) F (z*d/B) τ := by
  have hh := val_pos h
  rw [rhs,val_small] at hh
  apply joint_concave (b.fac hp hf).le ht hT
  · rw [rhs,val_small]
    exact (min_le_left _ _).trans (b.joint hc hc' hp hc2 hd hF h₀ hD
      (by by_contra! h'; rw [Nat.eq_zero_of_le_zero h'] at hh; norm_num [val] at hh))
  · rw [rhs,val_small]
    exact (min_le_right _ _).trans (b.joint hc hc' hp hc2 hd hF h₀ hD
      (by by_contra! h'; rw [Nat.eq_zero_of_le_zero h'] at hh; norm_num [val] at hh))

end Fan
end OpenQuantumProblem15
