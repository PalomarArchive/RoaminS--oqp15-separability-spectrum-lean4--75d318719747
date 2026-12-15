module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.ProductMask

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Maximal
open PurityContact Compress
variable {n m : ℕ}

theorem diagonal_zero {H : State n m} (hh : H.IsHermitian) (ht : H.trace.re ≤ 0)
    (hp : ∀ i, 0 ≤ (H i i).re) : ∀ i, H i i = 0 := by
  intro i
  have he := Finset.single_le_sum (s:=Finset.univ) (f:=fun i => (H i i).re)
    (fun j _ => hp j) (Finset.mem_univ i)
  rw [← Complex.re_sum] at he
  have hi := congrArg Complex.im (hh.apply i i)
  simp only [Complex.star_def,Complex.conj_im] at hi
  exact Complex.ext (le_antisymm (he.trans ht) (hp i)) (by rw [Complex.zero_im]; linarith)

theorem no_blocks {i : Fin n} {j : Fin m} {H : State n m}
    (hh : H.IsHermitian) (hz : ∀ k, H k k = 0)
    (he : H *ᵥ center i j = 0) (ht : partialTranspose H *ᵥ center i j = 0)
    (hp : ∀ (x : Fin n → ℂ) (y : Fin m → ℂ), x i = 0 ∨ y j = 0 → 0 ≤ (L H x y x y).re) :
    H = 0 := by
  have hA := masked_zero hh hz (mask i) 1
    (fun x y => hp _ _ (Or.inl (by simp [mask])))
  have hB := masked_zero hh hz 1 (mask j)
    (fun x y => hp _ _ (Or.inr (by simp [mask])))
  have hc (k l) : H (k,l) (i,j) = 0 := by rw [← center_col H i j (k,l),he,Pi.zero_apply]
  have hd (k l) : H (k,j) (i,l) = 0 := by
    change partialTranspose H (k,l) (i,j) = 0
    rw [← center_col (partialTranspose H) i j (k,l),ht,Pi.zero_apply]
  ext ⟨k,l⟩ ⟨r,s⟩ : 2
  change H (k,l) (r,s) = 0
  by_cases hk : k = i
  · subst k
    by_cases hl : l = j
    · subst l; rw [← hh.apply,hc,star_zero]
    by_cases hs : s = j
    · subst s; rw [← hh.apply,hd,star_zero]
    simpa [masked,Pair.prod,mask,hl,hs] using congrArg (fun M : State n m => M (i,l) (r,s)) hB
  by_cases hr : r = i
  · subst r
    by_cases hl : l = j
    · subst l; exact hd _ _
    by_cases hs : s = j
    · subst s; exact hc _ _
    simpa [masked,Pair.prod,mask,hl,hs] using congrArg (fun M : State n m => M (k,l) (i,s)) hB
  simpa [masked,Pair.prod,mask,hk,hr] using congrArg (fun M : State n m => M (k,l) (r,s)) hA

end Maximal
end OpenQuantumProblem15
