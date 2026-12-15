module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleWindows
public import OQP15.TriangleDiagonal

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {D W : Big} {x y z : ℝ} {w : Idx → ℝ}

theorem peak_ceiling (h : Near x y z w) (hD : D ∈ unitaryGroup _ ℂ) :
    peak (modelW D w) ≤ big x y z := by
  rw [peak,model_diag]
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (h.ranges i).2.2 (sq_nonneg ‖D (0,0) i‖)
  rwa [← Finset.sum_mul,row_unit hD,one_mul] at hh

theorem peak_variance (h : Near x y z w) (hD : D ∈ unitaryGroup _ ℂ)
    (hw : IsProductPositive (modelW D w)) (ht : Top (modelW D w)) :
    (peak (modelW D w)-4134/10000)*(5334/10000-peak (modelW D w)) ≤ xi (modelW D w)^2 := by
  let c := peak (modelW D w)
  have he : c = ∑ i, ‖D (0,0) i‖^2 * w i := model_diag D w _
  have hh := (costR_head hw ht).symm.trans (model_cost hD hw 0 0)
  have hg (i) : ‖D (0,0) i‖^2 * w i * (9468/10000) ≤
      ‖D (0,0) i‖^2 * w i ^2 + ‖D (0,0) i‖^2 * (4134/10000 * (5334/10000)) := by
    linarith only [mul_nonneg (sq_nonneg ‖D (0,0) i‖) (h.gap i)]
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hg i
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,
    row_unit hD] at hs
  unfold c at he
  linarith only [he,hh,hs]

theorem peak_cost (h : Near x y z w) (hD : D ∈ unitaryGroup _ ℂ)
    (hw : IsProductPositive (modelW D w)) (i j) :
    (1379/10000)^2 ≤ costR (modelW D w) i j := by
  rw [model_cost hD hw]
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun k _ =>
    mul_le_mul_of_nonneg_left (h.floor k) (sq_nonneg ‖D (i,j) k‖)
  rwa [← Finset.sum_mul,row_unit hD,one_mul] at hh

theorem tau_test (hw : IsProductPositive W) (ht : Top W)
    (hd : ∀ i j, (1379/10000)^2 ≤ costR W i j) :
    2*(1379/10000)^2 ≤ flank W^2 + tau W^2 + spill W := by
  have he := rowF_eq W
  rw [Fin.sum_univ_three,costR_head hw ht,rowF,Fin.sum_univ_three] at he
  have hh := flank_debt hw ht
  rw [debt,show blockTr W 0 = peak W + flank W by unfold flank; ring] at hh
  linarith only [he,hh,side_cost hw ht,hd 0 1,hd 0 2]

end Triangle

end OpenQuantumProblem15
