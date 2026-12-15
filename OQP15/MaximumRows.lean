module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.ProductAxis

@[expose] public section

/- OQP15.MaximumBound -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Maximal
open PurityContact Compress
variable {n m : ℕ}

theorem upper_bp {W : State n m} {i : Fin n} {j : Fin m}
    (hw : W.IsHermitian) (hp : Peaked W i j) :
    IsProductPositive (((W (i,j) (i,j)).re:ℂ) • (1 : State n m) - W) := by
  let c := (W (i,j) (i,j)).re
  let D := (c:ℂ) • (1 : State n m) - W
  have hh : D.IsHermitian :=
    (Matrix.isHermitian_one.smul (show IsSelfAdjoint (c:ℂ) by simp [IsSelfAdjoint])).sub hw
  have he (x : Fin n → ℂ) (y : Fin m → ℂ) (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1) :
      0 ≤ (L D x y x y).re := by
    have hu : star (Pair.prod x y) ⬝ᵥ Pair.prod x y = 1 := by
      rw [← one_mul (1:ℂ)]
      calc
        _ = (star x ⬝ᵥ x) * (star y ⬝ᵥ y) := by
          simp only [Pair.prod,dotProduct,Fintype.sum_prod_type,Pi.star_apply,star_mul,
            Finset.sum_mul,Finset.mul_sum]
          conv_rhs => rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [hx,hy]
    unfold D
    rw [L,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
      smul_eq_mul,hu,mul_one,Complex.sub_re,Complex.ofReal_re]
    exact sub_nonneg.mpr (hp x y hx hy)
  refine ⟨hh,fun x y => ?_⟩
  change 0 ≤ (L D x y x y).re
  by_cases hx : x = 0
  · simp [hx,L,Pair.prod,dotProduct,mulVec]
  by_cases hy : y = 0
  · simp [hy,L,Pair.prod,dotProduct,mulVec]
  obtain ⟨s,hs,hx'⟩ := normalize_factor hx
  obtain ⟨t,ht,hy'⟩ := normalize_factor hy
  have ha := he _ _ hx' hy'
  have hg : L D (s • x) (t • y) (s • x) (t • y) =
      star (s*t) * (s*t) * L D x y x y := by
    rw [scale0,scale1,scale2,scale3,star_mul]
    ring
  rw [hg,Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,Complex.re_ofReal_mul] at ha
  exact nonneg_of_mul_nonneg_right ha (sq_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero hs ht)))

theorem zero_slice {D : State n m} (hd : IsProductPositive D)
    {i : Fin n} {j : Fin m} (hz : D (i,j) (i,j) = 0) (k) :
    D (i,k) (i,j) = 0 := by
  have hh := piece_pos hd i
  have he : star (axis j) ⬝ᵥ piece D i i *ᵥ axis j = 0 := by
    simpa [piece,axis,dotProduct,mulVec,Pi.single_apply,ite_mul,mul_ite,
      apply_ite (star : ℂ → ℂ)] using hz
  have hk := congrFun (hh.dotProduct_mulVec_zero_iff.mp he) k
  simpa [piece,axis,dotProduct,mulVec,Pi.single_apply,mul_ite] using hk

end Maximal
end OpenQuantumProblem15

end

/- OQP15.MaximumRows -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Maximal
open PurityContact Compress
variable {n m : ℕ}

theorem first_order {W : State n m} {i : Fin n} {j : Fin m}
    (hw : W.IsHermitian) (hp : Peaked W i j) :
    (∀ k, k ≠ j → W (i,k) (i,j) = 0) ∧ (∀ l, l ≠ i → W (l,j) (i,j) = 0) := by
  let c := (W (i,j) (i,j)).re
  let D := (c:ℂ) • (1 : State n m) - W
  have hd : IsProductPositive D := upper_bp hw hp
  have hh : W (i,j) (i,j) = (c:ℂ) := by
    have h := congrArg Complex.im (hw.apply (i,j) (i,j))
    simp only [Complex.star_def,Complex.conj_im] at h
    exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)
  have hz : D (i,j) (i,j) = 0 := by
    rw [show D = (c:ℂ) • (1 : State n m) - W from rfl,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.one_apply_eq,smul_eq_mul,mul_one,hh,sub_self]
  constructor
  · intro k hk
    simpa [D,Matrix.one_apply,hk] using zero_slice hd hz k
  · intro l hl
    have he : (rev D) (j,i) (j,i) = 0 := hz
    simpa [rev,D,Matrix.one_apply,hl] using zero_slice (rev_bp hd) he l

end Maximal
end OpenQuantumProblem15

end
