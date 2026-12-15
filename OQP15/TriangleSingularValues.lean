module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleCeiling

@[expose] public section

/- OQP15.TrianglePad -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr
variable {X Y Z : Vec9} {r t b : ℝ} {D : Big} {w : Idx → ℝ}

abbrev J := Fin 2
abbrev Small := Sq 2
abbrev V4 := Vec 2 2

noncomputable def pad (A : Small) : M :=
  Fin.cases (e 0) (fun i => Fin.cases 0 (A i))

theorem pad_zero (A : Small) (j : I) : pad A 0 j = if j=0 then 1 else 0 := by
  change e 0 j = _
  simp [e,axis,Pi.single_apply]

theorem pad_first (A : Small) (i : J) : pad A i.succ 0 = 0 := rfl
theorem pad_apply (A : Small) (i j : J) : pad A i.succ j.succ = A i j := rfl

theorem pad_unit {A : Small} (ha : A ∈ unitaryGroup _ ℂ) : pad A ∈ unitaryGroup _ ℂ := by
  rw [mem_unitaryGroup_iff]
  ext i j : 2
  have he (k l : J) : ∑ p, A k p * star (A l p) = (1:Small) k l := by
    simpa only [Matrix.mul_apply,Matrix.star_apply] using
      congrArg (fun Q : Small => Q k l) (mem_unitaryGroup_iff.mp ha)
  have hf (k l : J) : ∑ p, A k p * star (A l p) = if k=l then 1 else 0 := by rw [he,Matrix.one_apply]
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [Matrix.mul_apply,Matrix.star_apply,Fin.sum_univ_succ (n:=2),pad_zero,pad_first,pad_apply] <;>
    simp only [Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero _),ite_true,ite_false,star_zero,
      star_one,zero_mul,mul_zero,one_mul,Finset.sum_const_zero,add_zero,zero_add,hf,
      Matrix.one_apply,Fin.succ_inj]

theorem pad_axis (A : Small) : (pad A)ᴴ *ᵥ e 0 = e 0 := by
  funext i
  rw [col0,conjTranspose_apply,pad_zero]
  simp [e,axis,Pi.single_apply,apply_ite (star : ℂ → ℂ)]

noncomputable def spin (W : Big) (A B : Small) :=
  (pad A ⊗ₖ pad B)*W*star (pad A ⊗ₖ pad B)

theorem spin_top (ht : Top W) {A B : Small} (ha : A ∈ unitaryGroup _ ℂ)
    (hb : B ∈ unitaryGroup _ ℂ) : Top (spin W A B) := by
  have he (u v : V) : L (spin W A B) u v u v =
      L W ((pad A)ᴴ *ᵥ u) ((pad B)ᴴ *ᵥ v) ((pad A)ᴴ *ᵥ u) ((pad B)ᴴ *ᵥ v) := by
    have hh := moved_L (pad A)ᴴ (pad B)ᴴ W u v
    rw [conjTranspose_kronecker,conjTranspose_conjTranspose,conjTranspose_conjTranspose] at hh
    unfold spin
    rw [Matrix.star_eq_conjTranspose,conjTranspose_kronecker]
    exact hh
  have hadj {C : Small} (h : C ∈ unitaryGroup _ ℂ) : (pad C)ᴴ ∈ unitaryGroup _ ℂ := by
    rw [mem_unitaryGroup_iff]
    change (pad C)ᴴ * ((pad C)ᴴ)ᴴ = 1
    rw [conjTranspose_conjTranspose]
    exact mem_unitaryGroup_iff'.mp (pad_unit h)
  intro x y hx hy
  rw [he,← product_entry (spin W A B) 0 0 0 0,he,pad_axis,pad_axis,product_entry]
  exact ht _ _ (unitary_move (hadj ha) hx) (unitary_move (hadj hb) hy)

end Triangle

end OpenQuantumProblem15

end

/- OQP15.TriangleSingular -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr
variable {X Y Z : Vec9} {r t b : ℝ} {D : Big} {w : Idx → ℝ}

noncomputable def links (W : Big) : V4 := fun p => W (p.1.succ,0) (0,p.2.succ)

theorem spin_links (W : Big) (A B : Small) :
    links (spin W A (Schmidt.conjB B)) = (A ⊗ₖ B) *ᵥ links W := by
  funext ⟨i,j⟩
  simp only [links,spin,Matrix.mul_apply,Matrix.star_apply,kroneckerMap_apply,mulVec,dotProduct,
    Fintype.sum_prod_type,Fin.sum_univ_succ (n:=2),pad_zero,pad_apply,pad_first]
  simp [Schmidt.conjB]
  ring

structure Aligned (W : Big) (t b : ℝ) : Prop where
  t_pos : 0 ≤ t
  b_pos : 0 ≤ b
  d11 : W (1,0) (0,1) = t
  d22 : W (2,0) (0,2) = b
  z12 : W (1,0) (0,2) = 0
  z21 : W (2,0) (0,1) = 0

theorem rotate_links (hD : D ∈ unitaryGroup _ ℂ) (hw : IsProductPositive (modelW D w))
    (ht : Top (modelW D w)) :
    ∃ B ∈ unitaryGroup Idx ℂ, IsProductPositive (modelW B w) ∧ Top (modelW B w) ∧
      ∃ t b : ℝ, Aligned (modelW B w) t b := by
  let R := modelW D w
  obtain ⟨A,ha,B,hb,s,hs,he⟩ := Schmidt.schmidt (Function.Embedding.refl J) (links R)
  let C := Schmidt.conjB B
  have hc := Schmidt.conjB_unit hb
  let T := pad A ⊗ₖ pad C
  have hu : T ∈ unitaryGroup _ ℂ := Schmidt.tensor_unit (pad_unit ha) (pad_unit hc)
  have heq : modelW (T*D) w = spin R A C := by
    simp only [spin,modelW,R,T,star_mul,Matrix.mul_assoc]
  refine ⟨_,Submonoid.mul_mem _ hu hD,?_⟩
  rw [heq]
  refine ⟨Schmidt.rotated_bp _ _ hw,spin_top ht ha hc, s 0,s 1,hs 0,hs 1,?_,?_,?_,?_⟩
  · change links (spin R A (Schmidt.conjB B)) (0,0) = _
    rw [spin_links,he]
    simp [Schmidt.diagV]
  · change links (spin R A (Schmidt.conjB B)) (1,1) = _
    rw [spin_links,he]
    simp [Schmidt.diagV]
  · change links (spin R A (Schmidt.conjB B)) (0,1) = _
    rw [spin_links,he]
    simp [Schmidt.diagV]
  · change links (spin R A (Schmidt.conjB B)) (1,0) = _
    rw [spin_links,he]
    simp [Schmidt.diagV]

end Triangle

end OpenQuantumProblem15

end

/- OQP15.TriangleSingularValues -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr
variable {X Y Z : Vec9} {r t b : ℝ} {D : Big} {w : Idx → ℝ}

theorem Aligned.tau_eq (ha : Aligned W t b) (hw : IsProductPositive W) (ht : Top W) :
    tau W^2 = t^2+b^2 := by
  rw [tau_entries hw ht]
  simp only [Fin.sum_univ_two,show (0:J).succ = (1:I) from rfl,show (1:J).succ = (2:I) from rfl,
    ha.d11,ha.d22,ha.z12,ha.z21]
  simp [Complex.norm_real,Real.norm_eq_abs]

theorem Aligned.bound (ha : Aligned W t b) (hw : IsProductPositive W) (ht : Top W) :
    t ≤ peak W ∧ b ≤ peak W := by
  have he (i : I) (hi : i ≠ 0) : ‖W (i,0) (0,i)‖ ≤ peak W := by
    have hh := link_bound hw ht (side_axis hi) (vn_unit (axis_unit i)) (vn_unit (axis_unit i))
    rw [link,product_entry,← hw.1.apply,norm_star] at hh
    exact hh
  have h1 := he 1 (by decide)
  have h2 := he 2 (by decide)
  rw [ha.d11,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha.t_pos] at h1
  rw [ha.d22,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha.b_pos] at h2
  exact ⟨h1,h2⟩

theorem Aligned.link_eq (ha : Aligned W t b) (hw : IsProductPositive W)
    (hu : Side u) (hv : Side v) :
    link W u v = star (v 1)*t*u 1 + star (v 2)*b*u 2 := by
  have he (i j : I) : W (0,j) (i,0) = star (W (i,0) (0,j)) := (hw.1.apply _ _).symm
  have hu' : u 0 = 0 := hu
  have hv' : v 0 = 0 := hv
  simp [link,L,dotProduct,mulVec,Pair.prod,e,axis,Pi.single_apply,Fin.sum_univ_three,
    Fintype.sum_prod_type,hu',hv',he,ha.d11,ha.d22,ha.z12,ha.z21]
  ring

theorem side_sq (hu : Side u) : vn u^2 = ‖u 1‖^2 + ‖u 2‖^2 := by
  rw [vn_total,Fin.sum_univ_three,hu]
  simp

theorem Aligned.mixed_cost (ha : Aligned W t b) (hw : IsProductPositive W)
    (hu : Side u) (hv : Side v) {a : ℝ} (ha0 : 0 ≤ a)
    (h1 : t ≤ a ∨ v 1 = 0) (h2 : b ≤ a ∨ v 2 = 0) :
    ‖link W u v‖ ≤ a * vn v * vn u := by
  have h (z : ℂ) (d : ℝ) (hd : 0 ≤ d) (he : d ≤ a ∨ z=0) :
      ‖star z * (d:ℂ)‖ ≤ a*‖z‖ := by
    rw [norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd,mul_comm]
    rcases he with he|rfl
    · exact mul_le_mul_of_nonneg_right he (norm_nonneg _)
    simp
  rw [ha.link_eq hw hu hv]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul (star (v 2)*_)]
  have he : ‖v 1‖*‖u 1‖ + ‖v 2‖*‖u 2‖ ≤ vn v*vn u := by
    apply le_of_sq_le_sq _ (mul_nonneg (vn_nonneg _) (vn_nonneg _))
    rw [mul_pow,side_sq hu,side_sq hv]
    linarith only [sq_nonneg (‖v 1‖*‖u 2‖ - ‖v 2‖*‖u 1‖)]
  linarith only [mul_le_mul_of_nonneg_right (h _ _ ha.t_pos h1) (norm_nonneg (u 1)),
    mul_le_mul_of_nonneg_right (h _ _ ha.b_pos h2) (norm_nonneg (u 2)),
    mul_le_mul_of_nonneg_left he ha0]

end Triangle

end OpenQuantumProblem15

end
