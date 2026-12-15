module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanExcess

@[expose] public section

namespace OpenQuantumProblem15

namespace Fan

theorem root_guard {C β γ θ u v x m : ℝ} (hc : 0 < C) (hβ : β*(1+θ)=1)
    (hb : 0 ≤ β) (hg : 0 ≤ γ) (he : γ=β*u+v) (hm : m ≤ x*u)
    (hd : 0 < C^2-γ*x)
    (hr : C*(1+θ)=u+γ*m/(C^2-γ*x)) :
    C^2 ≤ β*u*(C+x)+v*x := by
  have hh : (C*(1+θ)-u)*(C^2-γ*x)=γ*m :=
    (eq_div_iff hd.ne').mp (by linarith)
  have heq : C*(C^2-γ*x)=β*u*(C^2-γ*x)+β*γ*m := by
    linear_combination β*hh - C*(C^2-γ*x)*hβ
  apply le_of_mul_le_mul_left _ hc
  linarith only [heq,mul_le_mul_of_nonneg_left hm (mul_nonneg hb hg),
    congrArg (fun q => C*q*x) he]

theorem root_loss {l u v w r R a t i j : ℕ} {X Y Z C V M θ β : ℝ}
    (b : Physical X Y Z l u v w r R)
    (hc : val c ≤ C) (hC : 0 < C) (hc2 : C^2=1/2)
    (hv : 0 ≤ V) (ht : 0 ≤ θ) (hx : V ≤ 1-X)
    (hm : Overlap X Y Z V M) (hM : 0 ≤ M)
    (hβ : β*(1+θ)=1) (hb : 0 ≤ β) (hu : β ≤ 1)
    (hr : θ=0 ∨ C*(1+θ)=1-X-V+(β*(1-X-V)+V)*M/(C^2-(β*(1-X-V)+V)*X))
    (h : loss l u v w r R a t i j = true) :
    V*θ ≤ val a := by
  rcases hr with hθ|hr
  · rw [hθ,mul_zero]
    exact val_nonneg _
  let γ := β*(1-X-V)+V
  have hg : 0 ≤ γ := add_nonneg (mul_nonneg hb (sub_nonneg.mpr hx)) hv
  have hd : 0 < C^2-(1-X)*X := by linarith only [hc2,sq_nonneg (1/2-X)]
  have he : γ ≤ 1-X := by unfold γ; linarith only [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hx)]
  have hd' : 0 < C^2-γ*X :=
    hd.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_right he ((val_nonneg _).trans b.hl)) _)
  have hg' := root_guard (u:=1-X-V) (v:=V) hC hβ hb hg rfl
    (by linarith only [hm.1] : M ≤ X*(1-X-V)) hd' hr
  obtain ⟨h₁,h₂⟩ := OrbitSOS.beta_estimate hC ht hM hg hβ
    (by ring : 1-X=1-X-V+V) (by rfl : γ=β*(1-X-V)+V) hd hd' hg' hr
  exact actual_loss b hc hC hc2 hv ht hm h₁ h₂ h

end Fan
end OpenQuantumProblem15
