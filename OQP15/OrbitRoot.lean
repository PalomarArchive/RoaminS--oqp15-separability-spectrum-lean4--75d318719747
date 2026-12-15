module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.Orbit

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitWeight

noncomputable def clipped (a b d : ℝ) :=
  (Real.sqrt (b^2-4*a*min d 0)-b)/(2*a)

theorem clipped_spec {a b d : ℝ} (ha : 0 < a) (hb : 0 ≤ d → 0 ≤ b) :
    let r := clipped a b d
    0 ≤ r ∧ (r = 0 ↔ 0 ≤ d) ∧ a*r^2+b*r+d = max d 0 := by
  dsimp only
  by_cases hd : 0 ≤ d
  · have he : clipped a b d = 0 := by
      rw [clipped,min_eq_right hd,mul_zero,sub_zero,Real.sqrt_sq (hb hd),sub_self,zero_div]
    simp [he,hd]
  have hl := lt_of_not_ge hd
  let s := Real.sqrt (b^2-4*a*d)
  have he : s^2=b^2-4*a*d := Real.sq_sqrt (by nlinarith [mul_neg_of_pos_of_neg ha hl])
  have hs : b < s := by
    have hh : 0 ≤ s := Real.sqrt_nonneg _
    by_contra! h
    nlinarith [mul_neg_of_pos_of_neg ha hl]
  rw [clipped,min_eq_left hl.le,max_eq_right hl.le]
  have hr := div_pos (sub_pos.mpr hs) (show 0 < 2*a by positivity)
  refine ⟨hr.le,iff_of_false hr.ne' hd,?_⟩
  change a*((s-b)/(2*a))^2+b*((s-b)/(2*a))+d = 0
  field_simp
  linarith only [he]

noncomputable def θ (c w u v m : ℝ) :=
  let R := c^2-(u+v)*w
  let H := c^2-v*w
  clipped (c*H) (c*R+(c-u)*H-v*m) ((c-u)*R-(u+v)*m)

theorem continuous_θ {ι : Type} [TopologicalSpace ι] {c w u v m : ι → ℝ}
    (hc : Continuous c) (hw : Continuous w) (hu : Continuous u) (hv : Continuous v)
    (hm : Continuous m) (hp : ∀ i, 0 < c i) (hd : ∀ i, v i*w i < (c i)^2) :
    Continuous (fun i => θ (c i) (w i) (u i) (v i) (m i)) := by
  unfold θ clipped
  apply Continuous.div
  · fun_prop
  · fun_prop
  · intro i
    exact (mul_pos (by norm_num : (0:ℝ) < 2) (mul_pos (hp i) (sub_pos.mpr (hd i)))).ne'

structure Inputs (c w u v m : ℝ) : Prop where
  pos : 0 < c
  w0 : 0 ≤ w
  u0 : 0 ≤ u
  v0 : 0 ≤ v
  m0 : 0 ≤ m
  overlap : m ≤ w*u
  reserve : 0 < c^2-(u+v)*w-c*(u+v)/2

variable {c w u v m : ℝ}

theorem Inputs.R (h : Inputs c w u v m) : 0 < c^2-(u+v)*w := by
  linarith only [h.reserve,mul_nonneg h.pos.le (add_nonneg h.u0 h.v0)]

theorem Inputs.H (h : Inputs c w u v m) : 0 < c^2-v*w := by
  linarith only [h.R,mul_nonneg h.u0 h.w0]

theorem Inputs.spec (h : Inputs c w u v m) :
    let t := θ c w u v m
    let d := (c-u)*(c^2-(u+v)*w)-(u+v)*m
    0 ≤ t ∧ (t=0 ↔ 0 ≤ d) ∧
      (c*(1+t)-u)*(c^2*(1+t)-(u+v*(1+t))*w)-(u+v*(1+t))*m = max d 0 := by
  let R := c^2-(u+v)*w
  let H := c^2-v*w
  have hb (he : 0 ≤ (c-u)*R-(u+v)*m) : 0 ≤ c*R+(c-u)*H-v*m := by
    have hx : 0 ≤ c-u := nonneg_of_mul_nonneg_left
      (by linarith only [he,mul_nonneg (add_nonneg h.u0 h.v0) h.m0] : 0 ≤ (c-u)*R) h.R
    have hh : R ≤ H := by unfold R H; linarith only [mul_nonneg h.u0 h.w0]
    linarith only [he,mul_pos h.pos (show 0 < R from h.R),mul_nonneg h.u0 h.m0,
      mul_le_mul_of_nonneg_left hh hx]
  obtain ⟨h₁,h₂,h₃⟩ := clipped_spec (mul_pos h.pos (show 0 < H from h.H)) hb
  refine ⟨h₁,h₂,?_⟩
  rw [← show c*H*(θ c w u v m)^2+(c*R+(c-u)*H-v*m)*θ c w u v m+
    ((c-u)*R-(u+v)*m) = max ((c-u)*(c^2-(u+v)*w)-(u+v)*m) 0 from h₃]
  unfold R H
  ring

theorem Inputs.light (h : Inputs c w u v m) (hu : u ≤ v) : θ c w u v m = 0 := by
  apply h.spec.2.1.mpr
  linarith only [mul_le_mul_of_nonneg_left h.overlap (add_nonneg h.u0 h.v0),
    mul_pos h.pos h.reserve,mul_le_mul_of_nonneg_left hu (sq_nonneg c)]

end OrbitWeight
end OpenQuantumProblem15
