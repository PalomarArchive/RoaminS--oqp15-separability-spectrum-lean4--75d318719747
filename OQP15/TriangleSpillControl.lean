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

theorem scale_along (z : ℂ) (v : V) : along (z • v) = z • along v := by
  funext p
  simp only [along,Pair.prod,Pi.smul_apply,smul_eq_mul]
  ring

theorem scale_corner (z : ℂ) (X : Vec9) : corner (z • X) = z • corner X := by
  funext p
  by_cases h : p.1=0 ∨ p.2=0 <;> simp [corner,h]

theorem along_control (hw : IsProductPositive W) (ht : Top W) (hv : Side v) :
    peak W^2 * vn (corner (W *ᵥ along v))^2 ≤ budget W^2 / 2 * vn v^2 := by
  by_cases hn : v = 0
  · have hh : along (0:V) = 0 := by ext; simp [along,Pair.prod]
    simp [hn,hh,show corner (0:Vec9) = 0 by ext; simp [corner],vn]
  obtain ⟨z,hz,he⟩ := normalize_factor hn
  have hs : Side (z • v) := by rw [Side,Pi.smul_apply,hv,smul_zero]
  have hh := control hw ht hs he
  have hi := vn_unit he
  rw [scale_along,Matrix.mulVec_smul,scale_corner,vn_smul,mul_pow] at hh
  rw [vn_smul] at hi
  have hf : ‖z‖^2 * vn v^2 = 1 := by rw [← mul_pow,hi,one_pow]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (norm_pos_iff.mpr hz))
  linarith only [hh,congrArg (fun r => budget W^2*r) hf]

theorem across_control (hw : IsProductPositive W) (ht : Top W) (hu : Side u) :
    peak W^2 * vn (corner (W *ᵥ across u))^2 ≤ budget (rev W)^2 / 2 * vn u^2 := by
  have he (p : Idx) : corner (rev W *ᵥ along u) p = corner (W *ᵥ across u) p.swap := by
    have hh : (rev W *ᵥ along u) p = (W *ᵥ across u) p.swap := by
      simp only [mulVec,dotProduct,rev,along,across,Pair.prod]
      exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun ⟨i,j⟩ => by simp [mul_comm]
    simp [corner,hh,or_comm]
  have hf : vn (corner (rev W *ᵥ along u))^2 = vn (corner (W *ᵥ across u))^2 := by
    simp only [vn_total,he]
    exact (Equiv.prodComm _ _).sum_comp (fun j => ‖corner (W *ᵥ across u) j‖^2)
  have hh := along_control (rev_bp hw) (rev_top ht) hu
  rwa [hf,rev_peak] at hh

theorem origin_corner (hw : IsProductPositive W) (ht : Top W) :
    vn (corner (W *ᵥ origin))^2 = xi W^2 := by
  have hh := first_order hw.1 ht
  simp only [xi_sq,rayX,vn_total,col0,piece,origin,corner,center_col,
    Fintype.sum_prod_type,Fin.sum_univ_three]
  norm_num [hh.2 1 (by decide),hh.2 2 (by decide)]

end Triangle

end OpenQuantumProblem15
