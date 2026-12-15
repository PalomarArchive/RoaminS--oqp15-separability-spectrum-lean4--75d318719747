module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleCircle

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle

theorem mono_sym (s : ℝ) (p q : ℕ) :
    sixth s (mono p q 0 0) = sixth s (mono q p 0 0) := by
  rw [mono_head,mono_head,add_comm p]
  ring

theorem distribution {s : ℝ} (hs : s=lo ∨ s=hi) :
    (shiftR s:ℂ)^2 - (Complex.I * (Real.sqrt (spanR s):ℂ))^2 = (s:ℂ) ∧
    (prob s:ℂ)*((s:ℂ) - (shiftR s:ℂ)^2) = (s:ℂ)/2 := by
  constructor
  · rw [mul_pow,Complex.I_sq,← Complex.ofReal_pow,← Complex.ofReal_pow,
      Real.sq_sqrt (radial hs).1.le,spanR,Complex.ofReal_sub]
    ring
  exact_mod_cast (show prob s * (s - (shiftR s)^2) = s/2 from prob_mass hs)

theorem head00 (s : ℝ) : sixth s (mono 0 0 0 0) = 1 := by rw [mono_head]; ring
theorem head10 (s : ℝ) : sixth s (mono 1 0 0 0) = (shiftR s:ℂ) := by rw [mono_head]; ring

theorem head11 {s : ℝ} (hs : s=lo ∨ s=hi) : sixth s (mono 1 1 0 0) = (s:ℂ)/2 := by
  rw [mono_head]
  linear_combination (1-(prob s:ℂ)) * (distribution hs).1 - (distribution hs).2

theorem head20 {s : ℝ} (hs : s=lo ∨ s=hi) :
    sixth s (mono 2 0 0 0) = 2*(shiftR s:ℂ)^2 - (s:ℂ)/2 := by
  rw [mono_head]
  linear_combination ((prob s:ℂ)-1) * (distribution hs).1 + (distribution hs).2

theorem head21 {s : ℝ} (hs : s=lo ∨ s=hi) :
    sixth s (mono 2 1 0 0) = (shiftR s:ℂ)*(s:ℂ)/2 := by
  have he := head11 hs
  rw [mono_head] at he ⊢
  linear_combination (shiftR s:ℂ)*he

theorem head22 {s : ℝ} (hs : s=lo ∨ s=hi) :
    sixth s (mono 2 2 0 0) = (s:ℂ)*((s:ℂ)-(shiftR s:ℂ)^2)/2 := by
  rw [mono_head]
  linear_combination (1-(prob s:ℂ)) * ((shiftR s:ℂ)^2-(Complex.I*(Real.sqrt (spanR s):ℂ))^2+(s:ℂ)) * (distribution hs).1 -
    ((shiftR s:ℂ)^2+(s:ℂ)) * (distribution hs).2

end Triangle

end OpenQuantumProblem15
