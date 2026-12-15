module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.OrbitTouching

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitSOS

theorem physical_column (c ξ q r m : ℝ) (hc : 2*c^2=1)
    (hx : 0 ≤ ξ) (hq : ξ ≤ q) (hr : 0 ≤ r) (hm : 0 ≤ m)
    (hB : 0 < 1/2-q*r) :
    (1-2*q*r)*((c*ξ)^2*m/(1/2-ξ*r)^2) ≤ q^2*m/(1/2-q*r) := by
  let B := 1/2-q*r
  let b := 1/2-ξ*r
  have he : B ≤ b := by unfold B b; linarith [mul_le_mul_of_nonneg_right hq hr]
  have h : 0 < b := hB.trans_le he
  have hy : ξ*B ≤ q*b := by unfold B b; linarith
  have hsq := pow_le_pow_left₀ (mul_nonneg hx hB.le) hy 2
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (pow_pos h 2) hB).mpr
  change _ ≤ q^2*m*b^2
  rw [show 1-2*q*r=2*B by unfold B; ring,mul_pow]
  change 2*B * (c^2*ξ^2*m) * B ≤ q^2*m*b^2
  linear_combination B^2*ξ^2*m*hc + m*hsq

theorem physical_deficit (ξ w μ ν r : ℝ)
    (hx : 0 ≤ ξ) (hu : ξ ≤ 1-w-μ) (hm : ν ≤ μ)
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (hd : r ≤ w) (hb : 0 < 1-2*(1-w)*r) :
    (1/2-w)^2+(1-w)*r*(1-2*(1-w)*w)/(1-2*(1-w)*r)+(w-r)*ν/(1-2*(1-w)*r)
      ≤ 1/4-ξ*(w-r)/(1-2*ξ*r) := by
  have hh := secant w r 0 0 (1-w-ξ) hr hd (by linarith) (by linarith)
    (by simpa only [add_zero,sub_zero] using hb)
  simp only [add_zero,sub_zero,zero_mul,sub_sub_cancel] at hh
  refine le_trans ?_ hh
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hd)) hb.le)

end OrbitSOS
end OpenQuantumProblem15
