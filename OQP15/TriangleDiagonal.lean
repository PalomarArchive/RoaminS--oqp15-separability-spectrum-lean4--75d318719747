module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleParts

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

variable {D : Big} {w : Idx → ℝ}
noncomputable def modelW (D : Big) (w : Idx → ℝ) :=
  D * Matrix.diagonal (fun i => (w i:ℂ)) * star D

theorem model_top (hD : D ∈ unitaryGroup _ ℂ) (hw : IsProductPositive (modelW D w)) :
    ∃ B ∈ unitaryGroup Idx ℂ, IsProductPositive (modelW B w) ∧ Top (modelW B w) := by
  obtain ⟨T,hT,hb,ht⟩ := pick hw 0 0
  have he : T*modelW D w*star T = modelW (T*D) w := by
    simp only [modelW,star_mul,Matrix.mul_assoc]
  rw [he] at hb ht
  exact ⟨_,Submonoid.mul_mem _ hT hD,hb,ht⟩

theorem model_trace (hD : D ∈ unitaryGroup _ ℂ) (hs : ∑ i, w i = 1) :
    (modelW D w).trace = 1 := by
  rw [modelW,trace_mul_cycle,mem_unitaryGroup_iff'.mp hD,one_mul]
  simp [Matrix.trace,← Complex.ofReal_sum,hs]

theorem model_square (hD : D ∈ unitaryGroup _ ℂ) (w : Idx → ℝ) :
    modelW D w * modelW D w = modelW D (fun i => w i ^ 2) := by
  unfold modelW
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (star D) D,mem_unitaryGroup_iff'.mp hD,one_mul,
    ← Matrix.mul_assoc (Matrix.diagonal _),diagonal_mul_diagonal]
  simp [sq]

theorem model_eps (hD : D ∈ unitaryGroup _ ℂ) (w : Idx → ℝ) :
    eps (modelW D w) = 1-∑ i, w i^2 := by
  rw [eps,model_square hD,modelW,trace_mul_cycle,mem_unitaryGroup_iff'.mp hD,one_mul]
  simp [Matrix.trace,Complex.re_sum,-Complex.ofReal_pow]

theorem model_diag (D : Big) (w : Idx → ℝ) (i) :
    (modelW D w i i).re = ∑ j, ‖D i j‖^2 * w j := by
  rw [modelW,Matrix.mul_apply,Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal,star_apply,mul_right_comm,Complex.star_def,Complex.mul_conj',
    ← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]

theorem row_unit (hD : D ∈ unitaryGroup _ ℂ) (i) : ∑ j, ‖D i j‖^2 = 1 := by
  have he : modelW D (fun _ => 1) = 1 := by
    simp [modelW,Matrix.diagonal_one,mem_unitaryGroup_iff.mp hD]
  simpa [he] using (model_diag D (fun _ => 1) i).symm

theorem model_cost (hD : D ∈ unitaryGroup _ ℂ) (hw : IsProductPositive (modelW D w)) (i j : I) :
    costR (modelW D w) i j = ∑ k, ‖D (i,j) k‖^2 * w k^2 := by
  rw [← model_diag,← model_square hD,show modelW D w * modelW D w = modelW D w * (modelW D w)ᴴ by rw [hw.1.eq]]
  simp only [costR,Matrix.mul_apply,conjTranspose_apply,Complex.re_sum,Complex.star_def,
    Complex.mul_conj',← Complex.ofReal_pow,Complex.ofReal_re]

end Triangle

end OpenQuantumProblem15
