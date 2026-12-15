module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleCubature
public import OQP15.SchmidtGap

@[expose] public section

/- OQP15.TriangleWick -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

abbrev V := I → ℂ
abbrev M := Sq 3
abbrev Big := State 3 3
variable {W : Big} {A B U : M} {u v x y : V}

noncomputable def bracket (A : M) (u v : V) := star u ⬝ᵥ A *ᵥ v
noncomputable def wick (A B : M) := A.trace * B.trace + (A*B).trace
noncomputable def tensor (A B : M) : Tensor := fun i j k l => A i j * B k l
noncomputable def minorT (A B C D : M) : Tensor := tensor A B - tensor C D

theorem wick_tensor (A B : M) : gaussian (tensor A B) = wick A B := by
  simp only [wick,gaussian,Matrix.trace,Matrix.diag,Matrix.mul_apply,Finset.sum_mul_sum,tensor]

theorem wick_unit (hu : U ∈ unitaryGroup _ ℂ) (A B : M) :
    wick (Uᴴ*A*U) (Uᴴ*B*U) = wick A B := by
  have he : U*Uᴴ = 1 := mem_unitaryGroup_iff.mp hu
  have ht (A : M) : (Uᴴ*A*U).trace = A.trace := by rw [trace_mul_cycle,he,one_mul]
  have hm : Uᴴ*A*U*(Uᴴ*B*U) = Uᴴ*(A*B)*U := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ,he,one_mul]
  rw [wick,wick,hm,ht,ht,ht]

theorem tensor_eval (A B : M) (x : V) :
    quartic (tensor A B) x = bracket A x x * bracket B x x := by
  rw [mul_comm (bracket A x x)]
  simp only [quartic,tensor,bracket,dotProduct,mulVec,Pi.star_apply,
    Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem minor_eval (A B C D : M) (x : V) :
    quartic (minorT A B C D) x = bracket A x x * bracket B x x - bracket C x x * bracket D x x := by
  rw [← tensor_eval,← tensor_eval]
  simp only [minorT,quartic,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem minor_wick (A B C D : M) :
    gaussian (minorT A B C D) = wick A B - wick C D := by
  rw [← wick_tensor,← wick_tensor]
  simp only [minorT,gaussian,Pi.sub_apply,Finset.sum_sub_distrib]
  ring

theorem move_bracket (U A : M) (u v : V) :
    bracket (Uᴴ*A*U) u v = bracket A (U *ᵥ u) (U *ᵥ v) := by
  rw [bracket,bracket,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← star_mulVec]

end Triangle

end OpenQuantumProblem15

end

/- OQP15.TriangleMinor -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

noncomputable abbrev e (i : I) : V := axis i
noncomputable def block (W : Big) (u v : V) : M :=
  fun i j => bracket (piece W i j) u v

theorem block_pair (W : Big) (u v x y : V) :
    bracket (block W u v) x y = L W x u y v := by
  simp only [bracket,block,L,mulVec,dotProduct,Fintype.sum_prod_type,Pi.star_apply,
    Finset.mul_sum,Finset.sum_mul,Pair.prod,piece,star_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem axis_bracket (A : M) (i j : I) : bracket A (e i) (e j) = A i j := by
  simp [bracket,e,axis,dotProduct,mulVec,Pi.single_apply,ite_mul,mul_ite,
    apply_ite (star : ℂ → ℂ)]

theorem adj_bracket (hh : A.IsHermitian) (u v) :
    star (bracket A u v) = bracket A v u := by
  rw [bracket,bracket,Schmidt.flip (x:=v) (y:=A *ᵥ u),star_mulVec,hh.eq,dotProduct_mulVec]

theorem minor_pos (ha : A.PosSemidef) (u v) :
    0 ≤ (bracket A u u * bracket A v v - bracket A u v * bracket A v u).re := by
  let B : Matrix I (Fin 2) ℂ := fun i j => ![u i,v i] j
  have ht := (ha.conjTranspose_mul_mul_same B).det_nonneg
  rw [Matrix.det_fin_two] at ht
  have he (i j) : (Bᴴ*A*B) i j = bracket A (fun k => B k i) (fun k => B k j) := by
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply,conjTranspose_apply,bracket,mulVec,dotProduct,Pi.star_apply]
  simp only [he] at ht
  exact (Complex.nonneg_iff.mp ht).1

noncomputable def minors (W : Big) (u : V) :=
  minorT (block W (e 0) (e 0)) (block W u u) (block W (e 0) u) (block W u (e 0))

noncomputable def N (W : Big) (u : V) := (gaussian (minors W u)).re

theorem minor_positive (hw : IsProductPositive W) (u : V) (x : V) :
    0 ≤ (quartic (minors W u) x).re := by
  rw [minors,minor_eval]
  simp only [block_pair,same]
  exact minor_pos (psd hw x) _ _


end Triangle

end OpenQuantumProblem15

end
