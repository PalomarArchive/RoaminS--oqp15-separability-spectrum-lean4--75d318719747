module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.Tube
public import OQP15.Design

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle

noncomputable def lo : ℝ := (15-Real.sqrt 177)/2
noncomputable def hi : ℝ := (15+Real.sqrt 177)/2
noncomputable def mix : ℝ := (hi-1)/(hi-lo)
noncomputable def shiftR (s : ℝ) := (3-s)/Real.sqrt 24
noncomputable def spanR (s : ℝ) := s - (shiftR s)^2
noncomputable def prob (s : ℝ) := s/2 / spanR s

theorem endpoints : 1/2 < lo ∧ lo < 1 ∧ 1 < hi ∧ lo+hi=15 ∧ lo*hi=12 := by
  have he := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 177)
  have hh := Real.sqrt_nonneg (177:ℝ)
  unfold lo hi
  refine ⟨?_,?_,?_,by ring,?_⟩ <;> nlinarith

theorem mix_bounds : 0 < mix ∧ mix < 1 := by
  obtain ⟨_,ha,hb,_⟩ := endpoints
  have hh : 0 < hi-lo := by linarith
  exact ⟨div_pos (by linarith) hh,(div_lt_one hh).mpr (by linarith)⟩

theorem mix_id : mix*lo+(1-mix)*hi=1 ∧ mix*lo^2+(1-mix)*hi^2=3 := by
  obtain ⟨_,ha,hb,hs,hp⟩ := endpoints
  have ht : hi-lo ≠ 0 := by linarith
  have hh : mix*(hi-lo) = hi-1 := div_mul_cancel₀ _ ht
  have h1 : mix*lo+(1-mix)*hi=1 := by linarith
  refine ⟨h1,?_⟩
  have h2 := congrArg (fun r => r*(lo+hi)) h1
  linarith

theorem radial {s : ℝ} (hs : s=lo ∨ s=hi) :
    0 < spanR s ∧ 0 < prob s ∧ prob s < 1 ∧ (shiftR s)^2=(3*s-1)/8 := by
  obtain ⟨ha,hb,hc,hd,he⟩ := endpoints
  have h : 0 < s ∧ s^2=15*s-12 := by
    rcases hs with rfl|rfl <;> constructor <;> nlinarith
  have hx : (shiftR s)^2=(3*s-1)/8 := by
    rw [shiftR,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 24)]
    linarith [h.2]
  have ht : 0 < spanR s := by unfold spanR; linarith [h.1]
  exact ⟨ht,div_pos (by linarith [h.1]) ht,(div_lt_one ht).mpr
    (by unfold spanR; linarith [h.1]),hx⟩

theorem prob_mass {s : ℝ} (hs : s=lo ∨ s=hi) : prob s * spanR s = s/2 :=
  div_mul_cancel₀ _ (radial hs).1.ne'

end Triangle

end OpenQuantumProblem15
