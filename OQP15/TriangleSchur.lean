module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleSplit

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr
variable {X Y Z : Vec9} {r t b : ℝ} {D : Big} {w : Idx → ℝ}

theorem strict_schur {a d k x y r : ℝ} (ha : 0 < a) (hd : 0 < d) (hk : k < a*d)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hn : 0 < x+y) (hr : r^2 ≤ k*x*y) :
    2*r < a*x+d*y := by
  have hh : 0 < a*x+d*y := by
    rcases hx.eq_or_lt with he|he
    · rw [← he,mul_zero,zero_add]
      exact mul_pos hd (by linarith)
    exact add_pos_of_pos_of_nonneg (mul_pos ha he) (mul_nonneg hd.le hy)
  rcases (mul_nonneg hx hy).eq_or_lt with hf|hf
  · have hg : k*x*y = 0 := by rw [mul_assoc,← hf,mul_zero]
    nlinarith only [hr,hg,hh]
  have hg := mul_lt_mul_of_pos_right hk hf
  by_contra! h
  linarith only [hr,hg,pow_le_pow_left₀ hh.le h 2,sq_nonneg (a*x-d*y)]

theorem pair_square (W : Big) (X Y : Vec9) :
    (pairing W X Y).re^2 ≤ ‖pairing W X Y‖^2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

theorem size_pos9 (hn : X ≠ 0) : 0 < vn X^2 := by
  apply sq_pos_of_ne_zero
  unfold vn
  simpa using hn

theorem upper_schur {a d k : ℝ} (hw : W.IsHermitian) (ho : star X ⬝ᵥ Y = 0)
    (ha : a < r) (hd : d < r) (hk : k < (r-a)*(r-d))
    (hf : qf W X ≤ a*vn X^2) (hg : qf W Y ≤ d*vn Y^2)
    (hc : ‖pairing W Y X‖^2 ≤ vn Y^2*(k*vn X^2)) (hn : X+Y ≠ 0) :
    qf W (X+Y) < r * vn (X+Y)^2 := by
  have hp := size_pos9 hn
  rw [size_sum ho] at hp
  have hh := strict_schur (sub_pos.mpr ha) (sub_pos.mpr hd) hk
    (sq_nonneg (vn X)) (sq_nonneg (vn Y)) hp
    (r:=(pairing W Y X).re) (by linarith only [pair_square W Y X,hc])
  rw [qf_sum hw,size_sum ho]
  linarith only [hf,hg,hh]

theorem lower_schur {a d k : ℝ} (hw : W.IsHermitian) (ho : star X ⬝ᵥ Y = 0)
    (ha : r < a) (hd : r < d) (hk : k < (a-r)*(d-r))
    (hf : a*vn X^2 ≤ qf W X) (hg : d*vn Y^2 ≤ qf W Y)
    (hc : ‖pairing W Y X‖^2 ≤ vn Y^2*(k*vn X^2)) (hn : X+Y ≠ 0) :
    r * vn (X+Y)^2 < qf W (X+Y) := by
  have hp := size_pos9 hn
  rw [size_sum ho] at hp
  have hh := strict_schur (sub_pos.mpr ha) (sub_pos.mpr hd) hk
    (sq_nonneg (vn X)) (sq_nonneg (vn Y)) hp
    (r:= -(pairing W Y X).re) (by rw [neg_sq]; linarith only [pair_square W Y X,hc])
  rw [qf_sum hw,size_sum ho]
  linarith only [hf,hg,hh]

end Triangle

end OpenQuantumProblem15
