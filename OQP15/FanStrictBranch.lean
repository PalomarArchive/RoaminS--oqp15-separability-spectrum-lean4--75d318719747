module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanWeak
public import OQP15.FanStrict

@[expose] public section

namespace OpenQuantumProblem15

namespace Fan
open OrbitSOS

variable {l u v w r R a rad n N t T A B : ℕ} {X Y Z C ξ τ μ f F d α x β y ν : ℝ}

theorem Checks.strict_branch (q : Checks l u v w r R a rad n N t T A B)
    (b : Physical X Y Z l u v w r R)
    (o : Obstacle X Y Z C ξ τ μ f F d α)
    (hc : 2*C^2=1) (hc' : val c ≤ C) (hp : C ≤ val p)
    (hξ : 0 ≤ ξ) (hη : ξ ≤ 1-X+val a-ν)
    (ht : val t ≤ τ) (hn : val n ≤ ν) (hN : ν ≤ val N)
    (hy : 0 ≤ y) (hy' : y ≤ x) (hb : 0 ≤ β)
    (hβ : β^2=val (colHi l u v w R a n T))
    (hr : let z := 1-X+val a-val n
       val (rhs l u v w r R a n rad t T) ≤ jointR X Y Z C F d τ z)
    (he : let z := 1-X+val a-val n
       (X-Z)^2*f=(2*den Z z*val (Fan.minor l v w n)*X/val v)*y^2)
    (hj : let z := 1-X+val a-val n
       z^2*(1/2+τ)*val (Fan.minor l v w n)*X/(den Z z*val v) ≤ β^2)
    (hex : x^2=(X-Z)*ν/(2*den Z (1-X+val a-val n)))
    (hs : let z := 1-X+val a-val n
          let L := val (rhs l u v w r R a n rad t T)
          (α*τ+β*x+cross Z d z)^2 <
            L*((1/2-X)^2-val a*X+Z*((z+val n)*(1/2-z*X)/den Z z)+τ^2)+
              (L+val (boost l u v w r R a n N t T))*x^2) :
    False := by
  let e := q.bounds b
  have hh := hξ.trans hη
  have hg := gap_secant (t:=τ) e.z b.hd hn hh e.beta.2.2.1 hex
  have ham := e.amount ht hn hex q.off hg
  have hmin := e.hmin hc' hN hh hn
  have hpay := e.pay (T:=T) hmin o.col_nonneg he ham
  exact strict_obstacle o hc ((val_nonneg _).trans ht) b.hd e.z hη hn e.bounds.1
    e.beta.2.2.2 e.beta.2.2.1 (e.fac hp q.fac) (val_pos q.rhs_pos) hr hy hy' hb
    (val_nonneg _) (val_pos q.lower) he hj hs (by rw [hβ,boost,val_small]; exact min_le_right _ _)
    ((val_nonneg _).trans ham) hpay hg

end Fan
end OpenQuantumProblem15
