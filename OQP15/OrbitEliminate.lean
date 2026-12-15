module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.OrbitDual

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitWeight

noncomputable def axisLoss (D : ℝ) (z r : ℂ) := (D:ℂ)*z*star r

theorem loss_cast (D : ℝ) (z r u v : ℂ) :
    D*‖ip2 z r u v‖^2=D*‖z‖^2*‖u‖^2+D*‖r‖^2*‖v‖^2+
      2*bil u (axisLoss D z r*v) := by
  unfold ip2 axisLoss
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat,
    bil_cast,← Complex.mul_conj',Complex.star_def,map_add,map_mul,
    Complex.conj_ofReal,starRingEnd_self_apply]
  ring

theorem bil_add (a b u : ℂ) : bil (a+b) u=bil a u+bil b u := by
  rw [bil,star_add,add_mul,Complex.add_re]
  rfl

theorem complete {K : ℝ} (hk : 0 < K) (u v p r b : ℂ) :
    2*(bil p u+bil r v) - (K*‖v‖^2-2*bil u (b*v)) ≤
    2*bil (p+b/(K:ℂ)*r) u + ‖b‖^2/K*‖u‖^2+‖r‖^2/K := by
  have he : K*bil (b/(K:ℂ)*r) u=bil (star b*u) r := by
    have hn := Complex.ofReal_ne_zero.mpr hk.ne'
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_mul,bil_cast,star_mul,star_div₀,star_star,
      show star (K:ℂ)=(K:ℂ) by simp]
    field_simp
    ring
  have hv : bil (star b*u) v=bil u (b*v) := by rw [bil,star_mul,star_star,mul_assoc]; rfl
  have ht := dual_square (star b*u+r) v K
  rw [bil_add,hv] at ht
  have hh : ‖star b*u+r‖^2=‖b‖^2*‖u‖^2+‖r‖^2+2*bil (star b*u) r := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat,
      bil_cast,← Complex.mul_conj',Complex.star_def,map_add,map_mul,starRingEnd_self_apply]
    ring
  rw [hh,← he,div_mul_eq_mul_div] at ht
  rw [bil_add]
  field_simp
  linarith only [ht]

end OrbitWeight
end OpenQuantumProblem15
