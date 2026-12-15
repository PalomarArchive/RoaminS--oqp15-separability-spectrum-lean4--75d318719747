module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleFar

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr
variable {X Y Z : Vec9} {r t b : ℝ} {D : Big} {w : Idx → ℝ}

variable {z : ℂ}
noncomputable abbrev origin : Vec9 := center 0 0
noncomputable abbrev mid (u v : V) := along v + across u
noncomputable abbrev edge (z : ℂ) (u v : V) := z • origin + mid u v
noncomputable abbrev inside (z : ℂ) (X : Vec9) := z • origin + X

theorem decompose (X : Vec9) :
    ∃ (z : ℂ) (u v : V) (Y : Vec9), Side u ∧ Side v ∧ Tail Y ∧ X = edge z u v + Y := by
  let u := fun i => if i=0 then (0:ℂ) else X (i,0)
  let v := fun j => if j=0 then (0:ℂ) else X (0,j)
  refine ⟨X (0,0),u,v,corner X,by simp [Side,u],by simp [Side,v],corner_tail _,?_⟩
  funext ⟨i,j⟩
  by_cases hi : i=0 <;> by_cases hj : j=0 <;>
    simp [corner,edge,origin,center,mid,along,across,Pair.prod,u,v,
      e,axis,hi,hj]

theorem mid_entries (u v : V) (z : ℂ) (hx : Tail X) (i : I) (hi : i≠0) :
    (edge z u v + X) (0,i) = v i ∧ (edge z u v + X) (i,0) = u i := by
  simp [edge,origin,center,mid,along,across,Pair.prod,e,axis,hi,hx.1,hx.2]

theorem qf_sum (hw : W.IsHermitian) (X Y : Vec9) :
    qf W (X+Y) = qf W X + qf W Y + 2*(pairing W Y X).re := by
  have hh := congrArg Complex.re (adjoint_pair hw X Y)
  rw [Complex.star_def,Complex.conj_re] at hh
  unfold pairing at hh
  simp only [qf,star_add,mulVec_add,add_dotProduct,dotProduct_add,Complex.add_re,pairing]
  linarith only [hh]

theorem flip9 (X Y : Vec9) : star X ⬝ᵥ Y = star (star Y ⬝ᵥ X) := by
  simp only [dotProduct,star_sum,star_mul,Pi.star_apply,star_star]

theorem size_sum (hh : star X ⬝ᵥ Y = 0) : vn (X+Y)^2 = vn X^2 + vn Y^2 := by
  have he : star Y ⬝ᵥ X = 0 := by rw [flip9,hh,star_zero]
  simp only [vn_sq,star_add,dotProduct_add,add_dotProduct,hh,he,add_zero,zero_add,Complex.add_re]

theorem origin_size (z : ℂ) : vn (z • origin)^2 = ‖z‖^2 := by
  rw [vn_smul,vn_unit (center_unit 0 0),mul_one]

theorem origin_orth (h : X (0,0) = 0) (z : ℂ) : star (z • origin) ⬝ᵥ X = 0 := by
  rw [star_smul,smul_dotProduct,origin,coordinate,h,smul_zero]

theorem mid_zero (hu : Side u) (hv : Side v) : mid u v (0,0) = 0 := by
  unfold Side at hu hv
  simp [mid,along,across,Pair.prod,hu,hv]

theorem mid_orth (u v : V) (hx : Tail X) : star (mid u v) ⬝ᵥ X = 0 := by
  rw [flip9,← tail_dot hx]
  have hh : corner (mid u v) = 0 := by
    funext ⟨i,j⟩
    by_cases hi : i=0 <;> by_cases hj : j=0 <;>
      simp [hi,hj,corner,mid,along,across,e,axis,Pair.prod]
  rw [hh,dotProduct_zero,star_zero]

theorem edge_orth (z : ℂ) (u v : V) (hx : Tail X) : star (edge z u v) ⬝ᵥ X = 0 := by
  rw [edge,star_add,add_dotProduct,mid_orth _ _ hx,origin_orth (hx.1 0),add_zero]

theorem edge_size (z : ℂ) (hu : Side u) (hv : Side v) :
    vn (edge z u v)^2 = ‖z‖^2 + (vn v^2 + vn u^2) := by
  rw [edge,size_sum (origin_orth (mid_zero hu hv) _),origin_size,mid,middle_norm hu]

theorem inside_size (z : ℂ) (hx : Tail X) :
    vn (inside z X)^2 = ‖z‖^2 + vn X^2 := by
  rw [inside,size_sum (origin_orth (hx.1 0) _),origin_size]

end Triangle

end OpenQuantumProblem15
