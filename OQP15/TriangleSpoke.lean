module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleBlockCost

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

open GurvitsBarnum.Contr

variable {m : ℕ} {u v w : Fin m → ℂ}
theorem py (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    (ho : star u ⬝ᵥ v = 0) (a b : ℂ) :
    vn (a • u + b • v)^2 = ‖a‖^2 + ‖b‖^2 := by
  have he : star v ⬝ᵥ u = 0 := by rw [Schmidt.flip,ho,star_zero]
  simp only [vn_sq,star_add,star_smul,add_dotProduct,dotProduct_add,
    smul_dotProduct,dotProduct_smul,ho,he,hu,hv,smul_eq_mul,mul_zero,
    mul_one,add_zero,zero_add,Complex.star_def,Complex.mul_conj',← Complex.ofReal_pow,
    Complex.add_re,Complex.ofReal_re]

theorem bessel (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    (ho : star u ⬝ᵥ v = 0) (w : Fin m → ℂ) :
    ‖star u ⬝ᵥ w‖^2 + ‖star v ⬝ᵥ w‖^2 ≤ vn w^2 := by
  let z := (star u ⬝ᵥ w) • u + (star v ⬝ᵥ w) • v
  have he : vn z^2 = _ := py hu hv ho (star u ⬝ᵥ w) (star v ⬝ᵥ w)
  have hz : (star z ⬝ᵥ w).re = vn z^2 := by
    rw [he]
    simp only [z,star_add,star_smul,add_dotProduct,smul_dotProduct,smul_eq_mul,
      Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,Complex.add_re,Complex.ofReal_re]
  have hh := (Complex.re_le_norm _).trans (norm_dot_le z w)
  rw [hz] at hh
  rw [← he]
  nlinarith only [hh,sq_nonneg (vn z-vn w)]

noncomputable def fork (u v w : Fin m → ℂ) :=
  vecMulVec v (star u) + vecMulVec u (star w)

theorem dy_action (x y z : Fin m → ℂ) :
    vecMulVec x (star y) *ᵥ z = (star y ⬝ᵥ z) • x := by
  funext i
  simp only [mulVec,dotProduct,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem fork_bdd (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    (hw : star w ⬝ᵥ w = 1) (h1 : star u ⬝ᵥ v = 0) (h2 : star u ⬝ᵥ w = 0) :
    Bdd 1 (fork u v w) := by
  intro a b
  rw [one_mul]
  apply (norm_dot_le _ _).trans
  apply mul_le_mul_of_nonneg_left _ (vn_nonneg a)
  have he : star v ⬝ᵥ u = 0 := by rw [Schmidt.flip,h1,star_zero]
  have hh : vn (fork u v w *ᵥ b)^2 ≤ vn b^2 := by
    rw [fork,add_mulVec,dy_action,dy_action,py hv hu he]
    exact bessel hu hw h2 b
  nlinarith only [hh,vn_nonneg b]

end Triangle

end OpenQuantumProblem15
