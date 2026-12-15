module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanCol

@[expose] public section

namespace OpenQuantumProblem15

namespace Fan
def hMin (l u R a N : ℕ) := lo (dn c (dn (s-u+a-N) (l-R))) h
def etaMin (l u v w r R a n : ℕ) :=
  lo (dn (2*bLow l R a n) (dn (minor l v w n) u)) (up v (sq (u-r)))
def charge (l u v w r R a n N t : ℕ) :=
  dn (dn (hMin l u R a N) (etaMin l u v w r R a n))
    (baseL l u r a n+sqLo t+dn (l-R) n)

def boost (l u v w r R a n N t T : ℕ) :=
  small (charge l u v w r R a n N t) (colHi l u v w R a n T)

structure Checks (l u v w r R a rad n N t T A B : ℕ) : Prop where
  lower : 0 < v
  gap : R < l
  positive : 0 < s-u+a-n
  budget : 0 < bLow l R a n
  peak : ceiling l u a n < h
  fac : hi (up p (w-r)) (bLow l R a n) < 2*s
  rhs_pos : 0 < rhs l u v w r R a n rad t T
  off : up a u ≤ sqLo (Fan.gap l u)+gainL l u r a n
  col : 50000 ≤ dn (sqLo (bLow l R a n)) v
  cost : 10000 < dn (bLow l R a n) (h-ceiling l u a n)
  weighted : let D := rhs l u v w r R a n rad t T
             weights (alphaHi l v R t) (colHi l u v w R a n T) (fee l u w r R a n) D
               (D+boost l u v w r R a n N t T) (baseL l u r a n) (gainL l u r a n)
               (gainH l u R a n) (sqLo t) (sq T) (xLo l u R r a n) (xHi l u R r a n N)
               A B a n N (s-l) t r = true

variable {l u v w r R a rad n N t T A B : ℕ}

theorem extract (h : quadratic l u v w r R a rad n N t T A B = true) :
    Checks l u v w r R a rad n N t T A B := by
  simp only [quadratic,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv,hr⟩,hz⟩,hb⟩,hw⟩,_⟩,hf⟩,hp⟩,ha⟩,hc⟩,_⟩,he⟩,hh⟩ := h
  exact ⟨hv,hr,hz,lt_of_lt_of_le (by decide : 0 < 20000000) hb,
    lt_of_le_of_lt hw (by decide : 35000000 < Fan.h),hf,hp,ha,hc,he,hh⟩

end Fan
end OpenQuantumProblem15
