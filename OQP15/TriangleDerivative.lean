module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleMinor

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

noncomputable def congrM (A U : M) := Uᴴ*A*U
noncomputable def spinT (W : Big) (u : V) (U : M) :=
  minorT (congrM (block W (e 0) (e 0)) U) (congrM (block W u u) U)
    (congrM (block W (e 0) u) U) (congrM (block W u (e 0)) U)

theorem spin_pos (hw : IsProductPositive W) (u : V) (U : M) (x) :
    0 ≤ (quartic (spinT W u U) x).re := by
  have hh := minor_positive hw u (U *ᵥ x)
  simp only [spinT,minors,minor_eval,congrM,move_bracket] at hh ⊢
  exact hh

theorem spin_val (hu : U ∈ unitaryGroup _ ℂ) (W : Big) (u : V) :
    (gaussian (spinT W u U)).re = N W u := by
  simp only [N,spinT,minors,minor_wick,congrM,wick_unit hu]

theorem spin_entry (W : Big) (u v : V) (U : M) (i j) :
    congrM (block W u v) U i j = L W (U *ᵥ e i) u (U *ᵥ e j) v := by
  rw [← axis_bracket (congrM (block W u v) U) i j,congrM,move_bracket,block_pair]

noncomputable def peak (W : Big) := (W (0,0) (0,0)).re
def Top (W : Big) := Peaked W 0 0
def Side (u : V) := u 0 = 0

theorem product_entry (W : Big) (i j k l : I) :
    L W (e i) (e j) (e k) (e l) = W (i,j) (k,l) := by
  rw [← block_pair,axis_bracket,block,axis_bracket]
  rfl

theorem peak_value (hh : W.IsHermitian) :
    L W (e 0) (e 0) (e 0) (e 0) = (peak W:ℂ) := by
  rw [product_entry]
  have hv := congrArg Complex.im (hh.apply (0,0) (0,0))
  simp only [Complex.star_def,Complex.conj_im] at hv
  exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)

theorem unit_drop (u : V) : star (e 0) ⬝ᵥ u = u 0 := by
  simp [e,axis,dotProduct,Pi.single_apply,ite_mul,apply_ite (star : ℂ → ℂ)]

theorem drop_row (hh : W.IsHermitian) (ht : Top W) (hu : Side u) :
    L W (e 0) u (e 0) (e 0) = 0 := by
  rw [← block_pair,axis_bracket,block,bracket]
  have he (j) : (piece W 0 0 *ᵥ e 0) j = W (0,j) (0,0) := by
    simp [piece,e,axis,mulVec,dotProduct,Pi.single_apply,mul_ite]
  unfold dotProduct
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j=0
  · rw [hj,Pi.star_apply,hu,star_zero,zero_mul]
  rw [he,(first_order hh ht).1 _ hj,mul_zero]

theorem drop_col (hh : W.IsHermitian) (ht : Top W) (hx : Side x) :
    L W x (e 0) (e 0) (e 0) = 0 := by
  rw [← block_pair,bracket]
  have he (j) : (block W (e 0) (e 0) *ᵥ e 0) j = W (j,0) (0,0) := by
    simp [e,axis,mulVec,dotProduct,Pi.single_apply,mul_ite]
    exact axis_bracket _ _ _
  unfold dotProduct
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j=0
  · rw [hj,Pi.star_apply,hx,star_zero,zero_mul]
  rw [he,(first_order hh ht).2 _ hj,mul_zero]

end Triangle

end OpenQuantumProblem15
