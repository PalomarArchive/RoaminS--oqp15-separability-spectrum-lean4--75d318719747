module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleBigPeak
public import OQP15.TriangleTriple

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr
variable {X Y Z : Vec9} {r t b : ℝ} {D : Big} {w : Idx → ℝ}

theorem full_size (hu : Side u) (hv : Side v) (hx : Tail X) (z : ℂ) :
    vn (edge z u v + X)^2 = vn v^2 + vn u^2 + vn (inside z X)^2 := by
  rw [size_sum (edge_orth _ _ _ hx),edge_size z hu hv,inside_size z hx]
  ring

theorem full_qf (hw : IsProductPositive W) (ht : Top W) (hu : Side u) (hv : Side v)
    (X : Vec9) (z : ℂ) :
    qf W (edge z u v + X) = qf W (mid u v) + qf W (inside z X) +
      2*(pairing W X (mid u v)).re := by
  rw [qf_sum hw.1,edge,qf_sum hw.1,stationary hw ht hu hv,inside,qf_sum hw.1 (z • origin) X]
  simp only [pairing,mulVec_add,dotProduct_add,Complex.add_re,Complex.zero_re]
  ring

theorem necessary (ha : Aligned W t b) (hw : IsProductPositive W) (ht : Top W)
    (hr : W.trace = 1) (hc : 529/1000 < peak W) (he : xi W < 192/10000)
    {p a k : ℝ} (hp : 2365/10000 < p) (hk : capK W ≤ k) (ha0 : 0 ≤ a)
    (hu : Side u) (hv : Side v) (hx : Tail X) (z : ℂ)
    (hn : edge z u v + X ≠ 0) (hd : qf W (edge z u v + X) ≤ -p*vn (edge z u v + X)^2)
    (h1 : t ≤ a ∨ v 1=0) (h2 : b ≤ a ∨ v 2=0) :
    (p^2-a^2)*(p-2365/10000) ≤ p*k := by
  have hh := size_pos9 hn
  rw [full_size hu hv hx] at hh
  have h0 : 0 < peak W := by linarith
  apply three_cost hp (by linarith) (feeK_pos hw) (feeK_pos (rev_bp hw))
    (vn_nonneg (v)) (vn_nonneg u) (vn_nonneg (inside z X)) hh ((feeK_sq W hr).le.trans hk)
  rw [full_qf hw ht hu hv,full_size hu hv hx,mid,middle_val hw] at hd
  have h3 := ha.mixed_cost hw hu hv ha0 h1 h2
  have h4 : 0 ≤ qf W (along v) := hw.2 _ _
  have h5 : 0 ≤ qf W (across u) := hw.2 _ _
  have h6 : vn X ≤ vn (inside z X) := by
    apply le_of_sq_le_sq _ (vn_nonneg _)
    rw [inside_size z hx]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have h7 := (mid_cost hw ht h0 hu hv hx).trans (mul_le_mul_of_nonneg_right h6
    (add_nonneg (mul_nonneg (feeK_pos hw) (vn_nonneg _))
      (mul_nonneg (feeK_pos (rev_bp hw)) (vn_nonneg _))))
  have hr' (s : ℂ) : -s.re ≤ ‖s‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  have h8 := (hr' _).trans h7
  unfold mid at h8
  linarith only [hd,h3,h4,h5,h8,hr' (link W u v),inside_lower hw ht hr hc he hx z]

end Triangle

end OpenQuantumProblem15
