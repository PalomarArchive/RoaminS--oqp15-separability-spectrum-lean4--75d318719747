module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.RigiditySolve

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.Rigid


theorem value0 (H : Mat) : Q H a0 b0 =
    (H (0,1) (0,1)).re := by
  norm_num [Q,L,Pair.prod,a0,b0,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
    Complex.star_def,Complex.mul_re,Complex.mul_im]

theorem value1 (H : Mat) : Q H a1 b1 =
    (H (0,2) (0,2)).re := by
  norm_num [Q,L,Pair.prod,a1,b1,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
    Complex.star_def,Complex.mul_re,Complex.mul_im]

theorem value2 (H : Mat) : Q H a2 b2 =
    (H (1,0) (1,0)).re := by
  norm_num [Q,L,Pair.prod,a2,b2,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
    Complex.star_def,Complex.mul_re,Complex.mul_im]

theorem value3 (H : Mat) : Q H a3 b3 =
    (H (1,2) (1,2)).re := by
  norm_num [Q,L,Pair.prod,a3,b3,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
    Complex.star_def,Complex.mul_re,Complex.mul_im]

theorem value4 (H : Mat) : Q H a4 b4 =
    (H (2,0) (2,0)).re := by
  norm_num [Q,L,Pair.prod,a4,b4,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
    Complex.star_def,Complex.mul_re,Complex.mul_im]

theorem value5 (H : Mat) : Q H a5 b5 =
    (H (2,1) (2,1)).re := by
  norm_num [Q,L,Pair.prod,a5,b5,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
    Complex.star_def,Complex.mul_re,Complex.mul_im]

theorem value6 (H : Mat) : Q H a6 b6 =
    (H (0,0) (0,0)).re + (H (0,0) (0,1)).re + (H (0,0) (1,0)).re + (H (0,0) (1,1)).re + (H (0,1) (0,0)).re + (H (0,1) (0,1)).re + (H (0,1) (1,0)).re + (H (0,1) (1,1)).re + (H (1,0) (0,0)).re + (H (1,0) (0,1)).re + (H (1,0) (1,0)).re + (H (1,0) (1,1)).re + (H (1,1) (0,0)).re + (H (1,1) (0,1)).re + (H (1,1) (1,0)).re + (H (1,1) (1,1)).re := by
  norm_num [Q,L,Pair.prod,a6,b6,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
    Complex.star_def,Complex.mul_re,Complex.mul_im]
  ring

theorem value7 (H : Mat) : Q H a7 b7 =
    (H (0,0) (0,0)).re + -(H (0,0) (0,1)).re + -(H (0,0) (1,0)).re + (H (0,0) (1,1)).re + -(H (0,1) (0,0)).re + (H (0,1) (0,1)).re + (H (0,1) (1,0)).re + -(H (0,1) (1,1)).re + -(H (1,0) (0,0)).re + (H (1,0) (0,1)).re + (H (1,0) (1,0)).re + -(H (1,0) (1,1)).re + (H (1,1) (0,0)).re + -(H (1,1) (0,1)).re + -(H (1,1) (1,0)).re + (H (1,1) (1,1)).re := by
  norm_num [Q,L,Pair.prod,a7,b7,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
    Complex.star_def,Complex.mul_re,Complex.mul_im]
  ring

theorem value8 (H : Mat) : Q H a8 b8 =
    (H (0,0) (0,0)).re + -(H (0,0) (0,1)).im + -(H (0,0) (1,0)).im + -(H (0,0) (1,1)).re + (H (0,1) (0,0)).im + (H (0,1) (0,1)).re + (H (0,1) (1,0)).re + -(H (0,1) (1,1)).im + (H (1,0) (0,0)).im + (H (1,0) (0,1)).re + (H (1,0) (1,0)).re + -(H (1,0) (1,1)).im + -(H (1,1) (0,0)).re + (H (1,1) (0,1)).im + (H (1,1) (1,0)).im + (H (1,1) (1,1)).re := by
  norm_num [Q,L,Pair.prod,a8,b8,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
    Complex.star_def,Complex.mul_re,Complex.mul_im]
  ring

theorem value9 (H : Mat) : Q H a9 b9 =
    (H (0,0) (0,0)).re + (H (0,0) (0,1)).im + (H (0,0) (1,0)).im + -(H (0,0) (1,1)).re + -(H (0,1) (0,0)).im + (H (0,1) (0,1)).re + (H (0,1) (1,0)).re + (H (0,1) (1,1)).im + -(H (1,0) (0,0)).im + (H (1,0) (0,1)).re + (H (1,0) (1,0)).re + (H (1,0) (1,1)).im + -(H (1,1) (0,0)).re + -(H (1,1) (0,1)).im + -(H (1,1) (1,0)).im + (H (1,1) (1,1)).re := by
  norm_num [Q,L,Pair.prod,a9,b9,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
    Complex.star_def,Complex.mul_re,Complex.mul_im]
  ring

theorem value10 (H : Mat) : Q H a10 b10 =
    (H (0,0) (0,0)).re + (H (0,0) (0,2)).re + (H (0,0) (2,0)).re + (H (0,0) (2,2)).re + (H (0,2) (0,0)).re + (H (0,2) (0,2)).re + (H (0,2) (2,0)).re + (H (0,2) (2,2)).re + (H (2,0) (0,0)).re + (H (2,0) (0,2)).re + (H (2,0) (2,0)).re + (H (2,0) (2,2)).re + (H (2,2) (0,0)).re + (H (2,2) (0,2)).re + (H (2,2) (2,0)).re + (H (2,2) (2,2)).re := by
  norm_num [Q,L,Pair.prod,a10,b10,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
    Complex.star_def,Complex.mul_re,Complex.mul_im]
  ring

theorem value11 (H : Mat) : Q H a11 b11 =
    (H (0,0) (0,0)).re + -(H (0,0) (0,2)).re + -(H (0,0) (2,0)).re + (H (0,0) (2,2)).re + -(H (0,2) (0,0)).re + (H (0,2) (0,2)).re + (H (0,2) (2,0)).re + -(H (0,2) (2,2)).re + -(H (2,0) (0,0)).re + (H (2,0) (0,2)).re + (H (2,0) (2,0)).re + -(H (2,0) (2,2)).re + (H (2,2) (0,0)).re + -(H (2,2) (0,2)).re + -(H (2,2) (2,0)).re + (H (2,2) (2,2)).re := by
  norm_num [Q,L,Pair.prod,a11,b11,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
    Complex.star_def,Complex.mul_re,Complex.mul_im]
  ring

theorem value12 (H : Mat) : Q H a12 b12 =
    (H (0,0) (0,0)).re + -(H (0,0) (0,2)).im + -(H (0,0) (2,0)).im + -(H (0,0) (2,2)).re + (H (0,2) (0,0)).im + (H (0,2) (0,2)).re + (H (0,2) (2,0)).re + -(H (0,2) (2,2)).im + (H (2,0) (0,0)).im + (H (2,0) (0,2)).re + (H (2,0) (2,0)).re + -(H (2,0) (2,2)).im + -(H (2,2) (0,0)).re + (H (2,2) (0,2)).im + (H (2,2) (2,0)).im + (H (2,2) (2,2)).re := by
  norm_num [Q,L,Pair.prod,a12,b12,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
    Complex.star_def,Complex.mul_re,Complex.mul_im]
  ring

theorem value13 (H : Mat) : Q H a13 b13 =
    (H (0,0) (0,0)).re + (H (0,0) (0,2)).im + (H (0,0) (2,0)).im + -(H (0,0) (2,2)).re + -(H (0,2) (0,0)).im + (H (0,2) (0,2)).re + (H (0,2) (2,0)).re + (H (0,2) (2,2)).im + -(H (2,0) (0,0)).im + (H (2,0) (0,2)).re + (H (2,0) (2,0)).re + (H (2,0) (2,2)).im + -(H (2,2) (0,0)).re + -(H (2,2) (0,2)).im + -(H (2,2) (2,0)).im + (H (2,2) (2,2)).re := by
  norm_num [Q,L,Pair.prod,a13,b13,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
    Complex.star_def,Complex.mul_re,Complex.mul_im]
  ring

set_option maxHeartbeats 3000000 in
theorem initial {H : Mat} (p : IsProductPositive H) (s : ℝ) (hs : 0 < s)
    (e : (1+2*s) * Q H a0 b0 +
      (1+2*s) * Q H a1 b1 +
      s * Q H a2 b2 +
      1 * Q H a3 b3 +
      s * Q H a4 b4 +
      1 * Q H a5 b5 +
      (1/4:ℝ) * Q H a6 b6 +
      (1/4:ℝ) * Q H a7 b7 +
      (1/4:ℝ) * Q H a8 b8 +
      (1/4:ℝ) * Q H a9 b9 +
      (1/4:ℝ) * Q H a10 b10 +
      (1/4:ℝ) * Q H a11 b11 +
      (1/4:ℝ) * Q H a12 b12 +
      (1/4:ℝ) * Q H a13 b13 = 0) : Pattern H := by
  have p0 : 0 ≤ Q H a0 b0 := p.2 _ _
  have z0 : 0 ≤ (1+2*s) * Q H a0 b0 := mul_nonneg (by positivity) p0
  have p1 : 0 ≤ Q H a1 b1 := p.2 _ _
  have z1 : 0 ≤ (1+2*s) * Q H a1 b1 := mul_nonneg (by positivity) p1
  have p2 : 0 ≤ Q H a2 b2 := p.2 _ _
  have z2 : 0 ≤ s * Q H a2 b2 := mul_nonneg (by positivity) p2
  have p3 : 0 ≤ Q H a3 b3 := p.2 _ _
  have z3 : 0 ≤ 1 * Q H a3 b3 := mul_nonneg (by positivity) p3
  have p4 : 0 ≤ Q H a4 b4 := p.2 _ _
  have z4 : 0 ≤ s * Q H a4 b4 := mul_nonneg (by positivity) p4
  have p5 : 0 ≤ Q H a5 b5 := p.2 _ _
  have z5 : 0 ≤ 1 * Q H a5 b5 := mul_nonneg (by positivity) p5
  have p6 : 0 ≤ Q H a6 b6 := p.2 _ _
  have z6 : 0 ≤ (1/4:ℝ) * Q H a6 b6 := mul_nonneg (by positivity) p6
  have p7 : 0 ≤ Q H a7 b7 := p.2 _ _
  have z7 : 0 ≤ (1/4:ℝ) * Q H a7 b7 := mul_nonneg (by positivity) p7
  have p8 : 0 ≤ Q H a8 b8 := p.2 _ _
  have z8 : 0 ≤ (1/4:ℝ) * Q H a8 b8 := mul_nonneg (by positivity) p8
  have p9 : 0 ≤ Q H a9 b9 := p.2 _ _
  have z9 : 0 ≤ (1/4:ℝ) * Q H a9 b9 := mul_nonneg (by positivity) p9
  have p10 : 0 ≤ Q H a10 b10 := p.2 _ _
  have z10 : 0 ≤ (1/4:ℝ) * Q H a10 b10 := mul_nonneg (by positivity) p10
  have p11 : 0 ≤ Q H a11 b11 := p.2 _ _
  have z11 : 0 ≤ (1/4:ℝ) * Q H a11 b11 := mul_nonneg (by positivity) p11
  have p12 : 0 ≤ Q H a12 b12 := p.2 _ _
  have z12 : 0 ≤ (1/4:ℝ) * Q H a12 b12 := mul_nonneg (by positivity) p12
  have p13 : 0 ≤ Q H a13 b13 := p.2 _ _
  have z13 : 0 ≤ (1/4:ℝ) * Q H a13 b13 := mul_nonneg (by positivity) p13
  apply pattern
  · apply at_zero p
    have t : (1+2*s) * Q H a0 b0 = 0 := by linarith only [e,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13]
    exact (mul_eq_zero.mp t).resolve_left (by positivity)
  · apply at_zero p
    have t : (1+2*s) * Q H a1 b1 = 0 := by linarith only [e,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13]
    exact (mul_eq_zero.mp t).resolve_left (by positivity)
  · apply at_zero p
    have t : s * Q H a2 b2 = 0 := by linarith only [e,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13]
    exact (mul_eq_zero.mp t).resolve_left (by positivity)
  · apply at_zero p
    have t : 1 * Q H a3 b3 = 0 := by linarith only [e,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13]
    exact (mul_eq_zero.mp t).resolve_left (by positivity)
  · apply at_zero p
    have t : s * Q H a4 b4 = 0 := by linarith only [e,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13]
    exact (mul_eq_zero.mp t).resolve_left (by positivity)
  · apply at_zero p
    have t : 1 * Q H a5 b5 = 0 := by linarith only [e,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13]
    exact (mul_eq_zero.mp t).resolve_left (by positivity)
  · apply at_zero p
    have t : (1/4:ℝ) * Q H a6 b6 = 0 := by linarith only [e,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13]
    exact (mul_eq_zero.mp t).resolve_left (by positivity)
  · apply at_zero p
    have t : (1/4:ℝ) * Q H a7 b7 = 0 := by linarith only [e,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13]
    exact (mul_eq_zero.mp t).resolve_left (by positivity)
  · apply at_zero p
    have t : (1/4:ℝ) * Q H a8 b8 = 0 := by linarith only [e,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13]
    exact (mul_eq_zero.mp t).resolve_left (by positivity)
  · apply at_zero p
    have t : (1/4:ℝ) * Q H a9 b9 = 0 := by linarith only [e,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13]
    exact (mul_eq_zero.mp t).resolve_left (by positivity)
  · apply at_zero p
    have t : (1/4:ℝ) * Q H a10 b10 = 0 := by linarith only [e,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13]
    exact (mul_eq_zero.mp t).resolve_left (by positivity)
  · apply at_zero p
    have t : (1/4:ℝ) * Q H a11 b11 = 0 := by linarith only [e,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13]
    exact (mul_eq_zero.mp t).resolve_left (by positivity)
  · apply at_zero p
    have t : (1/4:ℝ) * Q H a12 b12 = 0 := by linarith only [e,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13]
    exact (mul_eq_zero.mp t).resolve_left (by positivity)
  · apply at_zero p
    have t : (1/4:ℝ) * Q H a13 b13 = 0 := by linarith only [e,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13]
    exact (mul_eq_zero.mp t).resolve_left (by positivity)

set_option maxHeartbeats 4000000 in
theorem impose (W : Mat) (hW : IsProductPositive W) (htr : W.trace = 1)
    (heq : (star canonicalVec1 ⬝ᵥ W.mulVec canonicalVec1).re +
           (star canonicalVec2 ⬝ᵥ W.mulVec canonicalVec2).re = -(Real.sqrt 2)⁻¹) :
    Pattern (scaled (Real.sqrt 2)⁻¹ W) := by
  let s := (Real.sqrt 2)⁻¹
  have hs : 0 < s := by unfold s; positivity
  have hs2 : 2*s^2=1 := by
    unfold s
    rw [inv_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have t := congrArg Complex.re htr
  norm_num [Matrix.trace,Fintype.sum_prod_type,Fin.sum_univ_succ] at t
  norm_num [canonicalVec1,canonicalVec2,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,
    Fin.sum_univ_succ,Complex.star_def,Complex.mul_re,Complex.mul_im,-Complex.ofReal_inv] at heq
  let B : ℝ := (W (0,1) (0,1)).re + (W (0,2) (0,2)).re + (W (1,0) (1,0)).re + (W (2,0) (2,0)).re + (W (0,1) (1,0)).re + (W (1,0) (0,1)).re + (W (0,2) (2,0)).re + (W (2,0) (0,2)).re
  have hB : B = -2*s := by
    have aux : s^2*B = -s := by
      have hs' : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
        field_simp
        nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
      rw [hs'] at heq
      unfold B s
      linarith only [heq]
    linarith only [aux,congrArg (fun t : ℝ => t*B) hs2]
  apply initial (scale_bp hW s) s hs
  rw [value0, value1, value2, value3, value4, value5, value6, value7, value8, value9, value10, value11, value12, value13]
  norm_num [scaled,d,Complex.mul_re,Complex.mul_im]
  unfold B at hB
  linear_combination t + s * hB +
    ((W (0,0) (0,0)).re + (1+s) * ((W (0,1) (0,1)).re + (W (0,2) (0,2)).re) - 1) * hs2

end OpenQuantumProblem15.Rigid
