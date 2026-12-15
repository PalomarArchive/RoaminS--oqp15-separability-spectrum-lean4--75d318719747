module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleMeans

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle

theorem m01 : twelve (mono 0 1 0 0) = (slopeR:ℂ) := (full_sym 0 1).trans m10
theorem m02 : twelve (mono 0 2 0 0) = 0 := (full_sym 0 2).trans m20
theorem m12 : twelve (mono 1 2 0 0) = 0 := (full_sym 1 2).trans m21

theorem mt00 : twelve (mono 0 0 1 1) = 1/2 := by
  rw [twelve,mono_tail (.inl rfl) 0 0 0,mono_tail (.inr rfl) 0 0 0]
  push_cast
  linear_combination mean₁/2
theorem mt10 : twelve (mono 1 0 1 1) = 0 := by
  rw [twelve,mono_tail (.inl rfl) 1 0 0,mono_tail (.inr rfl) 1 0 0]
  push_cast
  linear_combination tilt_product/2
theorem mt01 : twelve (mono 0 1 1 1) = 0 := by
  rw [twelve,mono_tail (.inl rfl) 0 1 0,mono_tail (.inr rfl) 0 1 0]
  push_cast
  linear_combination tilt_product/2
theorem mt11 : twelve (mono 1 1 1 1) = 1/2 := by
  rw [twelve,mono_tail (.inl rfl) 1 1 0,mono_tail (.inr rfl) 1 1 0]
  push_cast
  linear_combination tilt_third/2
theorem mtt : twelve (mono 0 0 2 2) = 1 := by
  rw [twelve,mono_tail (.inl rfl) 0 0 1,mono_tail (.inr rfl) 0 0 1]
  unfold spanR
  push_cast
  linear_combination mean₂/2 - tilt_third/2

abbrev I := Fin 3
abbrev Tensor := I → I → I → I → ℂ

def count2 (a i j : I) := (if i=a then 1 else 0 : ℕ)+(if j=a then 1 else 0)
noncomputable def node (z y : ℂ) : I → ℂ := ![1,z,y]

noncomputable def monomial (i j k l : I) : Pt :=
  fun z y => star (node z y i) * node z y j * (star (node z y k) * node z y l)

theorem tally (i j : I) (z y : ℂ) :
    node z y i * node z y j = z^(count2 1 i j)*y^(count2 2 i j) := by
  fin_cases i <;> fin_cases j <;> norm_num [count2,node,pow_two,mul_comm]

theorem powers (i j k l : I) :
    monomial i j k l = mono (count2 1 j l) (count2 1 i k) (count2 2 j l) (count2 2 i k) := by
  funext z y
  have he : monomial i j k l z y =
      star (node z y i * node z y k) * (node z y j * node z y l) := by
    rw [monomial,star_mul]; ring
  rw [he,tally,tally,star_mul,star_pow,star_pow,mono]
  ring

end Triangle

end OpenQuantumProblem15
