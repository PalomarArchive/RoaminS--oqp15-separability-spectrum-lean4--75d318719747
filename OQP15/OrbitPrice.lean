module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.OrbitRoot
public import OQP15.FanRoot
public import OQP15.FanBox

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitWeight

variable {c w u v m : ℝ}

theorem compatible (hc : 0 < c) (hs : c^2=1/2) (hq : u+v=1-w) :
    0 < c^2-(u+v)*w-c*(u+v)/2 := by
  rw [hq]
  have hl : c < 3/4 := by nlinarith
  nlinarith only [hs,hl,sq_nonneg (w-(1-c/2)/2)]

theorem Inputs.pair (h : Inputs c w u v m) :
    0 < (c^2-u*w)*(c^2-v*w)-u*v*(c+w)^2 := by
  have hh : 0 < 2*(c^2-(u+v)*w)-c*(u+v) := by linarith only [h.reserve]
  have hu := h.u0
  have hv := h.v0
  have hc := h.pos
  have hw := h.w0
  linarith only [mul_pos hh (show 0 < 2*c^2+c*(u+v) by positivity),
    mul_nonneg (sq_nonneg (u-v)) (show 0 ≤ c^2+2*c*w by positivity)]

theorem Inputs.rule (h : Inputs c w u v m) :
    let t := θ c w u v m
    let β := (1+t)⁻¹
    let γ := β*u+v
    0 < β ∧ β ≤ 1 ∧ β*(1+t)=1 ∧ 0 < c^2-γ*w ∧
    u+γ*m/(c^2-γ*w) ≤ c*(1+t) ∧
    (t=0 ∨ c*(1+t)=u+γ*m/(c^2-γ*w)) := by
  let t := θ c w u v m
  let b := (1+t)⁻¹
  let g := b*u+v
  have ht : 0 ≤ t := h.spec.1
  have hh : 0 < 1+t := by positivity
  have hb : 0 < b := inv_pos.mpr hh
  have he : b*(1+t)=1 := inv_mul_cancel₀ hh.ne'
  have hu : b ≤ 1 := (inv_le_one₀ hh).mpr (by linarith)
  have hg : g*(1+t)=u+v*(1+t) := by unfold g; linear_combination u*he
  have hd : 0 < c^2-g*w := by
    have hl : g ≤ u+v := add_le_add (mul_le_of_le_one_left h.u0 hu) le_rfl
    linarith only [h.R,mul_le_mul_of_nonneg_right hl h.w0]
  have hx : ((c*(1+t)-u)*(c^2-g*w)-g*m)*(1+t) =
      max ((c-u)*(c^2-(u+v)*w)-(u+v)*m) 0 := by
    rw [← h.spec.2.2]
    change _ = (c*(1+t)-u)*(c^2*(1+t)-(u+v*(1+t))*w)-(u+v*(1+t))*m
    linear_combination -((c*(1+t)-u)*w+m)*hg
  refine ⟨hb,hu,he,hd,?_,?_⟩
  · rw [← le_sub_iff_add_le']
    apply (div_le_iff₀ hd).mpr
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (by rw [hx]; exact le_max_right _ _) hh)
  by_cases hz : t=0
  · exact Or.inl hz
  have hn := lt_of_not_ge (mt h.spec.2.1.mpr hz)
  rw [max_eq_right hn.le] at hx
  right
  apply sub_eq_iff_eq_add'.mp
  apply (eq_div_iff hd.ne').mpr
  exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hh.ne')

theorem Inputs.weaker (h : Inputs c w u v m) (hv : v ≤ u) :
    u*w+v*(1+θ c w u v m)*(c+w)<c^2 := by
  obtain ⟨hb,_,he,hd,_,hh⟩ := h.rule
  rcases hh with hh|hh
  · rw [hh]
    linarith only [h.reserve,mul_le_mul_of_nonneg_left hv h.pos.le]
  have hg := Fan.root_guard h.pos he hb.le
    (add_nonneg (mul_nonneg hb.le h.u0) h.v0) rfl h.overlap hd hh
  have hu : (c^2-v*w)*(1+θ c w u v m) ≤ u*(c+w) := by
    have ht := h.spec.1
    have h₀ : 0 ≤ 1+θ c w u v m := by linarith
    linear_combination mul_le_mul_of_nonneg_right hg h₀ + u*(c+w)*he
  apply lt_of_mul_lt_mul_left _ h.H.le
  linarith only [h.pair,mul_le_mul_of_nonneg_left hu
    (mul_nonneg h.v0 (add_nonneg h.pos.le h.w0))]

theorem Inputs.price {Y Z ξ μ : ℝ} (h : Inputs c w u v m) (hq : u+v=1-w)
    (ho : Fan.Overlap w Y Z v m) (hx : 0 ≤ ξ) (hm : 0 ≤ μ) (hc : μ ≤ (1-w)/2)
    (hh : ξ ≤ 1-w+v*θ c w u v m-μ) : Fan.Price w Y Z c ξ μ := by
  obtain ⟨hb,hu,he,_,_,hr⟩ := h.rule
  refine ⟨hx,hm,hc,v,m,θ c w u v m,_,h.v0,h.spec.1,by linarith [h.u0],
    ho,h.m0,he,hb.le,hu,?_,hh⟩
  rw [show 1-w-v=u by linarith]
  exact hr

end OrbitWeight
end OpenQuantumProblem15
