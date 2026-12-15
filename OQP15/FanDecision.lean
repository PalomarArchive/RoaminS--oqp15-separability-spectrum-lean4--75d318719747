module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanExtract
public import OQP15.FanFee

@[expose] public section

namespace OpenQuantumProblem15

namespace Fan

variable {l u v w r R a rad n N t T A B : ℕ} {X Y Z τ ν α β V x : ℝ}

theorem Checks.bounds (q : Checks l u v w r R a rad n N t T A B)
    (b : Physical X Y Z l u v w r R) :
    Bounds l u v w r R a n X Y Z :=
  ⟨b,q.positive,q.budget,q.peak,q.gap,q.lower⟩

theorem decide_real (q : Checks l u v w r R a rad n N t T A B)
    (b : Physical X Y Z l u v w r R)
    (ht : val t ≤ τ) (hT : τ ≤ val T) (ht' : τ ≤ 1/2)
    (hn : val n ≤ ν) (hN : ν ≤ val N)
    (ha : α^2 ≤ (1-X-Y+Z)*(1-4*τ^2))
    (hb : β^2 = val (colHi l u v w R a n T))
    (hx : x^2=(X-Z)*ν/(2*(1/2-(1-X+val a-val n)*Z)))
    {d : ℝ} (hd : d^2=(X-Z)*Z*(Y-Z))
    (hv : V^2 ≤ (859/1000*((1-X+val a-val n)*d/(1/2-(1-X+val a-val n)*Z)))^2) :
    let z := 1-X+val a-val n
    let G := Z*((z+val n)*(1/2-z*X)/(1/2-z*Z))
    let D := val (rhs l u v w r R a n rad t T)
    let K := val (fee l u w r R a n)
    (α*τ+β*x+V)^2 < D*((1/2-X)^2-val a*X+G+τ^2)+
      (D+val (boost l u v w r R a n N t T))*x^2 ∨
    a=0 ∧ n=0 ∧ α^2+β^2+K < D := by
  let e := q.bounds b
  obtain ⟨hz,_,_,_,_⟩ := e.bounds
  have hh := fee_identity hz (val_nonneg n) e.beta.2.2.1 e.beta.2.2.2 hd
  rw [hh] at hv
  obtain ⟨h₁,h₂⟩ := e.gains
  have hv' := hv.trans (mul_le_mul_of_nonneg_right (e.fee_bound q.cost)
    ((val_nonneg _).trans h₁))
  obtain ⟨hx₁,hx₂⟩ := e.x_range hn hN
  rw [← hx] at hx₁ hx₂
  have hw := weighted_strict _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q.weighted
    α β V τ x _ (ha.trans (e.alpha ht ht')) hb.le hv' (sq_range ht hT).1 (sq_range ht hT).2
    hx₁ hx₂ h₁ h₂
  rcases hw with hg|hg
  · left
    rw [val_add] at hg
    apply lt_of_lt_of_le hg
    refine add_le_add ?_ le_rfl
    apply mul_le_mul_of_nonneg_left _ (val_nonneg _)
    linarith only [e.base q.off]
  · exact .inr ⟨hg.1,hg.2.2.2.1,hg.2.2.2.2.2.2.2⟩

end Fan
end OpenQuantumProblem15
