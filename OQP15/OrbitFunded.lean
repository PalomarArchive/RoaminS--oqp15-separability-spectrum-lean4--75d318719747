module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.OrbitPrice

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitWeight

def Funded (C w u m a b : ℝ) :=
  b*w<C ∧ b/a*(u+b*m/(C-b*w)) ≤ C

variable {C w u v m n a b : ℝ}

theorem funded_mono (hc : 0 < C) (hw : 0 ≤ w) (hm : 0 ≤ m)
    (ha : 0 < a) (hb : 0 ≤ b) {g : ℝ} (hh : b*C ≤ g) (hd : g*w<C^2)
    (hp : b/a*(u+g*m/(C^2-g*w)) ≤ C) : Funded C w u m a b := by
  have he : b*w<C := by
    apply lt_of_mul_lt_mul_right _ hc.le
    linarith only [mul_le_mul_of_nonneg_right hh hw,hd]
  refine ⟨he,le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (div_nonneg hb ha.le)) hp⟩
  rw [div_le_div_iff₀ (sub_pos.mpr he) (sub_pos.mpr hd)]
  linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg hc.le hm)]

theorem funded_trace (hc : 0 < C) (hv : 0 ≤ v) (hn : n ≤ w*v)
    (ha : 0 < a) (hb : 0 ≤ b) (hh : b*w+b/a*v<C) : Funded C w v n a b := by
  have hx := div_nonneg hb ha.le
  have he : b*w<C := by linarith only [hh,mul_nonneg hx hv]
  refine ⟨he,?_⟩
  apply le_of_mul_le_mul_right _ (sub_pos.mpr he)
  rw [mul_assoc,add_mul,div_mul_cancel₀ _ (sub_pos.mpr he).ne']
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn hb) hx,
    mul_lt_mul_of_pos_left hh hc]

theorem paid (h : Inputs C w u v m) (hv : v ≤ u) (hn : n ≤ w*v)
    (ha : 0 < a) (hb : 0 < b) (he : a=b*(1+θ C w u v m))
    (hf : a*C ≤ u+v*(1+θ C w u v m)) :
    Funded C w u m a b ∧ Funded C w v n b a := by
  obtain ⟨hβ,_,h₁,hd,hp,_⟩ := h.rule
  let t := θ C w u v m
  let β := (1+t)⁻¹
  have eq : b/a=β := by
    rw [he]
    unfold β t
    have ht := h.spec.1
    have ht' : 0 < 1+θ C w u v m := by linarith
    field_simp
  constructor
  · have hh : b*C ≤ β*u+v := by
      have hk : b=β*a := by rw [← eq,div_mul_cancel₀ _ ha.ne']
      rw [hk,mul_assoc]
      apply le_trans (mul_le_mul_of_nonneg_left hf hβ.le)
      change β*(u+v*(1+t)) ≤ β*u+v
      exact le_of_eq (by linear_combination v*h₁)
    apply funded_mono h.pos h.w0 h.m0 ha hb.le hh (sub_pos.mp hd)
    rw [eq]
    apply le_trans (mul_le_mul_of_nonneg_left hp hβ.le)
    exact le_of_eq (by linear_combination C*h₁)
  · apply funded_trace h.pos h.v0 hn hb ha.le
    rw [show a/b=1+t by rw [he,mul_div_cancel_left₀ _ hb.ne']]
    apply lt_of_mul_lt_mul_right _ h.pos.le
    unfold t
    linarith only [h.weaker hv,mul_le_mul_of_nonneg_right hf h.w0]

end OrbitWeight
end OpenQuantumProblem15
