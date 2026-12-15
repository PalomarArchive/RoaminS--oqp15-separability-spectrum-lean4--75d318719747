module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleControl
public import OQP15.TriangleFloorPeak
public import OQP15.TriangleSpokeTest

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr
noncomputable abbrev joint (W : Big) (x y : V) := block (rev W) x y
noncomputable def localW (W : Big) (U : M) :=
  (U ⊗ₖ (1 : M))ᴴ * W * (U ⊗ₖ (1 : M))

theorem local_bp (hw : IsProductPositive W) (U : M) : IsProductPositive (localW W U) := by
  have hh := Schmidt.rotated_bp Uᴴ (1:M) hw
  change IsProductPositive ((Uᴴ ⊗ₖ (1:M))*W*(Uᴴ ⊗ₖ (1:M))ᴴ) at hh
  simpa only [localW,conjTranspose_kronecker,conjTranspose_one,conjTranspose_conjTranspose] using hh

theorem piece_local (W : Big) (U : M) (i j) :
    piece (localW W U) i j = joint W (U *ᵥ e i) (U *ᵥ e j) := by
  ext a b : 2
  change localW W U (i,a) (j,b) = _
  rw [← product_entry (localW W U) i a j b,joint,← axis_bracket (block _ _ _) a b,block_pair,rev_L]
  rw [localW,L,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← star_mulVec,
    moved,moved,one_mulVec,one_mulVec]
  rfl

theorem joint_axes (W : Big) (i j) : joint W (e i) (e j) = piece W i j := by
  ext a b : 2
  rw [joint,← axis_bracket (block _ _ _) a b,block_pair,rev_L,product_entry]
  rfl

theorem joint_zero (hw : IsProductPositive W) (ht : Top W) (hx : Side x) :
    joint W (e 0) x 0 0 = 0 := by
  rw [joint,block,bracket,unit_drop,mulVec,dotProduct,Fin.sum_univ_three]
  have hz (i : I) (hi : i ≠ 0) : piece (rev W) 0 0 0 i = 0 := by
    change W (0,0) (i,0) = 0
    rw [← hw.1.apply, (first_order hw.1 ht).2 i hi, star_zero]
  rw [hx,hz 1 (by decide),hz 2 (by decide)]
  ring

theorem mixed_bound (hw : IsProductPositive W) (ht : Top W) (hx : Side x) :
    (vn (joint W (e 0) x *ᵥ e 0) + vn (joint W x (e 0) *ᵥ e 0))^2 ≤
      blockTr W 0 * (joint W x x).trace.re := by
  let U : M := fun i j => ![e 0 i,x i,0] j
  have hu (i : I) : U *ᵥ e i = fun k => U k i := by
    ext k
    simp [e,axis,mulVec,dotProduct,Pi.single_apply,mul_ite]
  have h0 : U *ᵥ e 0 = e 0 := (hu 0).trans rfl
  have h1 : U *ᵥ e 1 = x := (hu 1).trans rfl
  have he (i : I) : star (e i) ⬝ᵥ e i = 1 := axis_unit i
  have hz : bracket (piece (localW W U) 0 1) (e 0) (e 0) = 0 := by
    rw [piece_local,h0,h1,axis_bracket,joint_zero hw ht hx]
  have hh := corners (by decide : 0 < 3) (local_bp hw U) (by decide : (0:I)≠1)
    (he 0) (he 1) ((unit_drop _).trans (side_axis (by decide))) hz
  rw [piece_star (local_bp hw U).1] at hh
  simp only [blockTr,piece_local,h0,h1,joint_axes] at hh
  exact hh

end Triangle

end OpenQuantumProblem15
