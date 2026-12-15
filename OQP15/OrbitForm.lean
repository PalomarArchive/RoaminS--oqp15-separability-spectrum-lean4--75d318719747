module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.OrbitEndpoint
public import OQP15.OrbitEliminate
public import OQP15.OrbitSmall

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitWeight
open RankTwo

noncomputable def K (x : V) (E D s : ℝ) := E-s-D*toe x
noncomputable def drift (x : V) (E D s : ℝ) :=
  axisLoss D (x (2,0)) (x (2,2))/(K x E D s:ℂ)
noncomputable def H (x : V) (E D s : ℝ) :=
  D*‖x (2,0)‖^2+‖axisLoss D (x (2,0)) (x (2,2))‖^2/K x E D s
noncomputable def detY (y : V) (a h : ℝ) :=
  determinant (y (0,0)) (y (0,1)) (y (1,0)) (y (1,1)) a h
noncomputable def charge (y : V) (a h : ℝ) (p q : ℂ) :=
  adjRow p q (y (0,0)) (y (0,1)) (y (1,0)) (y (1,1)) a h
noncomputable def amount (v : R3) (g s : ℝ) := g*width (v 0) (v 1)+s*‖v 2‖^2
noncomputable def left (x y : V) (E D g s : ℝ) (v : R3) :=
  val (base E x (total y) D) v-amount v g s

variable {x y : V}

theorem unit_y (h : Contact x y) (ha : Aligned x y) :
    width (y (0,0)) (y (0,1))+width (y (1,0)) (y (1,1))=1 := by
  have hn := unit_sum h.frame.ri
  rw [(ha.1 0).1,(ha.1 0).2,(ha.1 1).1,(ha.1 1).2,(ha.1 2).1,norm_zero] at hn
  unfold width
  linarith only [hn]

theorem left_eq (ha : Aligned x y) (E D g s : ℝ) (v : R3) :
    left x y E D g s v =
    (E-g-D*‖x (2,0)‖^2)*‖v 0‖^2+(E-g)*‖v 1‖^2+
      (‖ip2 (y (0,0)) (y (0,1)) (v 0) (v 1)‖^2+
       ‖ip2 (y (1,0)) (y (1,1)) (v 0) (v 1)‖^2)+
      (K x E D s*‖v 2‖^2-2*bil (v 0) (axisLoss D (x (2,0)) (x (2,2))*v 2)) := by
  have hz : star (last x) ⬝ᵥ v=ip2 (x (2,0)) (x (2,2)) (v 0) (v 2) := by
    simp [last,dotProduct,ip2,Fin.sum_univ_succ,ha.2.1]
  have hi : star (zeroRow y) ⬝ᵥ v=ip2 (y (0,0)) (y (0,1)) (v 0) (v 1) := by
    simp [zeroRow,dotProduct,ip2,Fin.sum_univ_succ,(ha.1 0).2]
  have hj : star (oneRow y) ⬝ᵥ v=ip2 (y (1,0)) (y (1,1)) (v 0) (v 1) := by
    simp [oneRow,dotProduct,ip2,Fin.sum_univ_succ,(ha.1 1).2]
  rw [left,affine,hz,loss_cast,val,total,add_mulVec,dotProduct_add,P_test,P_test,
    Complex.add_re,Complex.ofReal_re,Complex.ofReal_re,hi,hj]
  unfold K toe amount width lengthSq
  ring

structure Valid (x : V) (E D g s : ℝ) : Prop where
  bot : 0 < K x E D s
  mid : 0 < E-g
  top : H x E D s < E-g

theorem dual_row {E D g s : ℝ} (h : Contact x y) (ha : Aligned x y)
    (hv : Valid x E D g s) (v p : R3) :
    let a := E-g
    let r := H x E D s
    detY y a r*(2*(star p ⬝ᵥ v).re-left x y E D g s v) ≤
      charge y a r (p 0+drift x E D s*p 2) (p 1)+detY y a r*(‖p 2‖^2/K x E D s) := by
  have ht := unit_y h ha
  have hd := minor_pos hv.mid hv.top ht
  have hh := test_row hv.mid hv.top ht (v 0) (v 1) (p 0+drift x E D s*p 2) (p 1)
  have he := complete hv.bot (v 0) (v 2) (p 0) (p 2) (axisLoss D (x (2,0)) (x (2,2)))
  have hp : (star p ⬝ᵥ v).re=bil (p 0) (v 0)+bil (p 1) (v 1)+bil (p 2) (v 2) := by
    simp [dotProduct,bil,Fin.sum_univ_succ,add_assoc]
  dsimp only [detY,charge]
  rw [hp,left_eq ha]
  apply le_trans _ (add_le_add hh le_rfl)
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ hd.le
  unfold H drift
  linarith only [he]

end OrbitWeight
end OpenQuantumProblem15
