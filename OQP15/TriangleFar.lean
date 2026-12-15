module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleCeiling

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr
variable {X Y Z : Vec9} {r t b : ℝ} {D : Big} {w : Idx → ℝ}

open GurvitsBarnum
abbrev Tail (X : Vec9) := Far 0 0 X

theorem qf_bp_upper (hw : IsProductPositive W) (X : Vec9) :
    qf W X ≤ W.trace.re*vn X^2 := by
  have ht : 0 ≤ W.trace.re := by
    rw [← blockTr_sum]
    exact Finset.sum_nonneg fun i _ => blockTr_pos hw i
  have hh : Bdd W.trace.re W := norm_dot_mulVec_le_of_sum_norm_sq_le W ht (F2_bp hw)
  rw [qf,sq,← mul_assoc]
  exact (Complex.re_le_norm _).trans (hh X X)

theorem tail_dot (hx : Tail X) (Y : Vec9) :
    star X ⬝ᵥ corner Y = star X ⬝ᵥ Y := by
  refine Finset.sum_congr rfl fun ⟨i,j⟩ _ => ?_
  by_cases hi : i=0
  · simp [hi,hx.1]
  by_cases hj : j=0
  · simp [hj,hx.2]
  simp [corner,hi,hj]

theorem corner_tail (X : Vec9) : Tail (corner X) :=
  ⟨fun i => by simp [corner],fun i => by simp [corner]⟩

theorem tail_cut (hx : Tail X) (i : Idx) : Pair.prod cutV cutV i * X i = X i := by
  rcases i with ⟨k,l⟩
  by_cases hk : k=0
  · simp [hk,hx.1]
  by_cases hl : l=0
  · simp [hl,hx.2]
  simp [Pair.prod,cutV,hk,hl]

theorem core_form (hx : Tail X) (W : Big) : qf (coreW W) X = qf W X := by
  unfold qf
  congr 1
  simp only [coreW,masked,mulVec,dotProduct,Pi.star_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hi := congrArg star (tail_cut hx i)
  rw [star_mul] at hi
  rw [mul_assoc (star _ * W i j),tail_cut hx,← mul_assoc (star (X i)) _ (X j),← mul_assoc (star (X i)) _ (W i j),hi,mul_assoc]

theorem tail_size (hx : Tail X) : vn X^2 =
    ‖X (1,1)‖^2 + ‖X (1,2)‖^2 + ‖X (2,1)‖^2 + ‖X (2,2)‖^2 := by
  simp [vn_total,Fintype.sum_prod_type,Fin.sum_univ_three,hx.1,hx.2,add_assoc]

theorem tail_form (hx : Tail X) (W : Big) :
    qf W X = (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
      star (X (i.succ,j.succ))*W (i.succ,j.succ) (k.succ,l.succ)*X (k.succ,l.succ)).re := by
  simp only [qf,dotProduct,mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ (n:=2),Pi.star_apply,
    hx.1,hx.2,star_zero,zero_mul,mul_zero,Finset.sum_const_zero,zero_add,
    Finset.mul_sum,mul_assoc]

end Triangle

end OpenQuantumProblem15
