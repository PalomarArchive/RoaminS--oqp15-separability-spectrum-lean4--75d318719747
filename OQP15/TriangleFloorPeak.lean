module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleFloor

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

theorem floor_peak (hw : IsProductPositive W) (ht : Top W) (hr : W.trace = 1)
    (hd : 1 - (W*W).trace.re ≤ 332/10000) : 272/1000 < peak W := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (blockTr W) Finset.univ_nonempty
  have hh : ∑ j, blockTr W j ≤ ∑ _j : I, blockTr W i := Finset.sum_le_sum hi
  rw [blockTr_sum,hr,Complex.one_re,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at hh
  norm_num at hh
  obtain ⟨y,hy,he,hf⟩ := axis_data hw ht i
  apply floor_scalar y hy (show 1/3 ≤ blockTr W i by linarith) he _ hd
  rw [← hf]
  exact debt_single (by decide : 0 < 3) hw hr i

noncomputable def flank (W : Big) := blockTr W 0 - peak W

theorem flank_eq (W : Big) : flank W = (W (0,1) (0,1)).re + (W (0,2) (0,2)).re := by
  simp only [flank,blockTr,peak,Matrix.trace,Matrix.diag,piece,Fin.sum_univ_three,Complex.add_re]
  ring

theorem flank_pos (hw : IsProductPositive W) : 0 ≤ flank W := by
  rw [flank_eq]
  exact add_nonneg
    (Complex.nonneg_iff.mp ((piece_pos hw 0).diag_nonneg (i:=1))).1
    (Complex.nonneg_iff.mp ((piece_pos hw 0).diag_nonneg (i:=2))).1

theorem flank_debt (hw : IsProductPositive W) (ht : Top W) :
    2*peak W*flank W ≤ debt W 0 0 := by
  let A := piece W 0 0
  let B : Sq 2 := A.submatrix Fin.succ Fin.succ
  have hp : B.PosSemidef := (piece_pos hw 0).submatrix Fin.succ
  have he : B.trace.re = flank W := by
    rw [flank_eq]
    simp [B,A,Matrix.trace,piece,Fin.sum_univ_two]
  have hb : F2 B ≤ flank W^2 := by
    have hh := pos_defect hp
    have hi := (Complex.nonneg_iff.mp hp.trace_nonneg).2.symm
    rw [defect,Complex.sub_re,Complex.mul_re,hi,mul_zero,sub_zero,he] at hh
    rw [← F2_trace,hp.isHermitian.eq,sq]
    exact sub_nonneg.mp hh
  have hz (i : Fin 2) : A i.succ 0 = 0 := (first_order hw.1 ht).1 _ (Fin.succ_ne_zero _)
  have hz' (i : Fin 2) : A 0 i.succ = 0 := by
    rw [← (show A.IsHermitian from (piece_pos hw 0).isHermitian).apply 0 i.succ,hz,star_zero]
  have ha : A 0 0 = (peak W:ℂ) := by
    rw [← peak_value hw.1,product_entry]
    rfl
  have hf : F2 A = peak W^2 + F2 B := by
    simp only [F2,B,Fin.sum_univ_succ,hz,hz',ha,submatrix_apply]
    simp [Complex.norm_real,Real.norm_eq_abs]
  rw [debt,show piece W 0 0 = A from rfl,hf]
  have hx : blockTr W 0 = peak W + flank W := by unfold flank; ring
  rw [hx]
  linarith

end Triangle

end OpenQuantumProblem15
