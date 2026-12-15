module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.OrbitDisk
public import OQP15.OrbitDet
public import OQP15.FanOverlap

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace OrbitWeight
open RankTwo

abbrev R2 := Fin 2 → ℂ
abbrev R3 := Fin 3 → ℂ

noncomputable def line (x : V) (a : R2) : R3 :=
  fun i => a 0*x (0,i)+a 1*x (1,i)

noncomputable def last (x : V) : R3 := fun i => x (2,i)

noncomputable def lengthSq (p : R3) := ‖p 0‖^2+‖p 1‖^2+‖p 2‖^2

theorem line_smul (x : V) (a : R2) (z : ℂ) : line x (z • a)=z • line x a := by
  funext i
  simp only [line,Pi.smul_apply,smul_eq_mul]
  ring

theorem line_continuous (x : V) : Continuous (line x) := by
  apply continuous_pi
  intro i
  unfold line
  fun_prop

theorem length_continuous : Continuous lengthSq := by unfold lengthSq; fun_prop

theorem unit_length (p : R3) {z : ℂ} (hz : ‖z‖=1) : lengthSq (z • p) = lengthSq p := by
  simp [lengthSq,hz]

theorem line_total (U : Basis2) (x : V) (j : Fin 3) :
    ‖line x (U.val 0) j‖^2 + ‖line x (U.val 1) j‖^2 = ‖x (0,j)‖^2 + ‖x (1,j)‖^2 := by
  let v : R2 := ![x (0,j),x (1,j)]
  have he := Schmidt.isometry U.property v v
  have hh (i : Fin 2) : (U.val *ᵥ v) i = line x (U.val i) j := by
    simp [mulVec,dotProduct,Fin.sum_univ_succ,line,v]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add,Complex.ofReal_pow,← Complex.mul_conj']
  simp [dotProduct,Fin.sum_univ_succ,hh] at he
  simpa [line,v,Complex.star_def,mul_comm] using he

theorem line_pair (U : Basis2) (x : V) :
    lengthSq (line x (U.val 0))+lengthSq (line x (U.val 1))=
      width (x (0,0)) (x (0,1))+width (x (1,0)) (x (1,1))+width (x (0,2)) (x (1,2)) := by
  unfold lengthSq width
  linarith only [line_total U x 0,line_total U x 1,line_total U x 2]

noncomputable def link (x : V) (a : R2) := ‖star (last x) ⬝ᵥ line x a‖^2

theorem link_continuous (x : V) : Continuous (link x) := by
  have h := line_continuous x
  unfold link dotProduct
  fun_prop

theorem unit_link (x : V) (p : R2) {z : ℂ} (hz : ‖z‖=1) : link x (z • p)=link x p := by
  rw [link,line_smul,dotProduct_smul,smul_eq_mul,norm_mul,hz,one_mul]
  rfl

theorem link_overlap {x y : V} (h : Contact x y) (ha : Aligned x y)
    (U : Basis2) :
    Fan.Overlap (tailMass x) (tailMass (trn x)) (toe x)
      (lengthSq (line x (U.val 1))) (link x (U.val 0)) := by
  let p := line x (U.val 0)
  let b := width (p 0) (p 1)
  have he := unit_sum h.frame.le
  rw [ha.2.1,ha.2.2,norm_zero] at he
  have hf : b ≤ 1-tailMass x-tailMass (trn x)+toe x := by
    change b ≤ 1-(‖x (2,0)‖^2+‖x (2,2)‖^2)-(‖x (0,2)‖^2+‖x (2,2)‖^2)+‖x (2,2)‖^2
    unfold b width p
    linarith only [he,line_total U x 0,line_total U x 1,sq_nonneg ‖line x (U.val 1) 0‖,
      sq_nonneg ‖line x (U.val 1) 1‖]
  have hw : 1-tailMass x-lengthSq (line x (U.val 1))-b=‖p 2‖^2 := by
    have hh := line_pair U x
    unfold lengthSq width at hh
    rw [ha.2.2,norm_zero] at hh
    unfold tailMass b width p lengthSq
    linarith only [he,hh]
  apply Fan.overlap (x:=tailMass x) (z:=toe x) (sq_nonneg _) (le_add_of_nonneg_left (sq_nonneg _))
    (show 0 ≤ b by unfold b width; positivity) hf (by rw [hw]; positivity)
  rw [hw,show tailMass x-toe x=‖x (2,0)‖^2 by unfold tailMass toe; ring]
  unfold link
  apply pow_le_pow_left₀ (norm_nonneg _)
  have hg : star (last x) ⬝ᵥ line x (U.val 0) =
      star (x (2,0))*p 0+star (x (2,2))*p 2 := by simp [dotProduct,last,Fin.sum_univ_succ,ha.2.1,p]
  rw [hg]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_star,norm_star]
  apply add_le_add
  · apply Real.le_sqrt_of_sq_le
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
  · apply Real.le_sqrt_of_sq_le
    rw [mul_pow]
    exact le_rfl

end OrbitWeight
end OpenQuantumProblem15
