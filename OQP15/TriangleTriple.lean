module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleSchur

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

theorem three_cost {p a l k f g x y z : ℝ} (hp : l < p) (hp0 : 0 < p)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hn : 0 < x^2+y^2+z^2) (hk : (f+g)^2 ≤ k)
    (he : p*(x^2+y^2)-2*a*x*y+(p-l)*z^2 ≤ 2*z*(f*x+g*y)) :
    (p^2-a^2)*(p-l) ≤ p*k := by
  let m := max x y
  have hc : (p^2-a^2)*m^2 ≤ p * (p*(x^2+y^2)-2*a*x*y) := by
    unfold m
    rcases le_total x y with h|h
    · rw [max_eq_right h]
      linarith only [sq_nonneg (p*x-a*y)]
    rw [max_eq_left h]
    linarith only [sq_nonneg (p*y-a*x)]
  have hd : f*x+g*y ≤ (f+g)*m := by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hf)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hg)
  have h1 : (p^2-a^2)*m^2 + p*(p-l)*z^2 ≤ 2*p*z*((f+g)*m) := by
    linarith only [hc,mul_le_mul_of_nonneg_left he hp0.le,
      mul_le_mul_of_nonneg_left hd (mul_nonneg hp0.le hz)]
  by_contra! h
  have h2 : (p*(f+g))^2 < (p^2-a^2)*(p*(p-l)) := by
    linarith only [mul_lt_mul_of_pos_left h hp0,mul_le_mul_of_nonneg_left hk (sq_nonneg p)]
  have h3 : 0 < p*(p-l) := mul_pos hp0 (sub_pos.mpr hp)
  have h4 : 0 < p^2-a^2 := pos_of_mul_pos_left (lt_of_le_of_lt (sq_nonneg _) h2) h3.le
  have h5 : 0 < m^2+z^2 := by
    have hh := pow_le_pow_left₀ hx (show x ≤ m from le_max_left _ _) 2
    have hh' := pow_le_pow_left₀ hy (show y ≤ m from le_max_right _ _) 2
    linarith only [hh,hh',hn,sq_nonneg z]
  have h6 := strict_schur h4 h3 h2 (sq_nonneg m) (sq_nonneg z) h5
    (r:=p*(f+g)*m*z) (by exact le_of_eq (by ring))
  linarith only [h1,h6]

end Triangle

end OpenQuantumProblem15
