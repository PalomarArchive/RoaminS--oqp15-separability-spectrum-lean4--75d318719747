module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleHead

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle

noncomputable def slopeR := 2 / Real.sqrt 24

theorem mean₁ : (mix:ℂ)*lo+(1-(mix:ℂ))*hi=1 := by exact_mod_cast mix_id.1
theorem mean₂ : (mix:ℂ)*lo^2+(1-(mix:ℂ))*hi^2=3 := by exact_mod_cast mix_id.2

theorem tilt_mean : (mix:ℂ)*shiftR lo+(1-(mix:ℂ))*shiftR hi=(slopeR:ℂ) := by
  simp only [shiftR,slopeR,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_ofNat]
  linear_combination -(1/(Real.sqrt 24:ℂ))*mean₁

theorem tilt_product :
    (mix:ℂ)*((shiftR lo:ℂ)*lo)+(1-(mix:ℂ))*((shiftR hi:ℂ)*hi)=0 := by
  simp only [shiftR,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_ofNat]
  linear_combination 3/(Real.sqrt 24:ℂ)*mean₁ - 1/(Real.sqrt 24:ℂ)*mean₂

theorem shift_square {s : ℝ} (hs : s=lo ∨ s=hi) :
    (shiftR s:ℂ)^2 = (3*(s:ℂ)-1)/8 := by exact_mod_cast (radial hs).2.2.2

theorem tilt_second :
    (mix:ℂ)*(shiftR lo:ℂ)^2+(1-(mix:ℂ))*(shiftR hi:ℂ)^2=1/4 := by
  rw [shift_square (.inl rfl),shift_square (.inr rfl)]
  linear_combination 3*mean₁/8

theorem tilt_third :
    (mix:ℂ)*((lo:ℂ)*(shiftR lo:ℂ)^2)+(1-(mix:ℂ))*((hi:ℂ)*(shiftR hi:ℂ)^2)=1 := by
  rw [shift_square (.inl rfl),shift_square (.inr rfl)]
  linear_combination 3*mean₂/8 - mean₁/8

theorem full_sym (p q : ℕ) :
    twelve (mono p q 0 0) = twelve (mono q p 0 0) := by
  rw [twelve,mono_sym lo p q,mono_sym hi p q,twelve]

theorem m00 : twelve (mono 0 0 0 0) = 1 := by rw [twelve,head00,head00]; ring
theorem m10 : twelve (mono 1 0 0 0) = (slopeR:ℂ) := by
  rw [twelve,head10,head10,tilt_mean]
theorem m11 : twelve (mono 1 1 0 0) = 1/2 := by
  rw [twelve,head11 (.inl rfl),head11 (.inr rfl)]
  linear_combination mean₁/2
theorem m20 : twelve (mono 2 0 0 0) = 0 := by
  rw [twelve,head20 (.inl rfl),head20 (.inr rfl)]
  linear_combination 2*tilt_second - mean₁/2
theorem m21 : twelve (mono 2 1 0 0) = 0 := by
  rw [twelve,head21 (.inl rfl),head21 (.inr rfl)]
  linear_combination tilt_product/2
theorem m22 : twelve (mono 2 2 0 0) = 1 := by
  rw [twelve,head22 (.inl rfl),head22 (.inr rfl)]
  linear_combination mean₂/2 - tilt_third/2

end Triangle

end OpenQuantumProblem15
