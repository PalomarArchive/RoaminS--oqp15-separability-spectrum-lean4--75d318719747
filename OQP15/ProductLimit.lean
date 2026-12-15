module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.ProductBlocks
public import OQP15.ProductPhases
public import OQP15.ProductMinor
public import OQP15.ProductError

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Maximal
open PurityContact Compress
variable {n m : ℕ}

def BetaLimit (i : Fin n) (j : Fin m) (H : State n m) (X T : Vec n m) (r : ℝ) :=
  ∀ (a : Fin n → ℂ) (b : Fin m → ℂ), a i = 0 → b j = 0 → ∀ α : ℂ, α ≠ 0 →
    2 * (star α / α * ((r:ℂ) * phi X a b * phi T a (star b))).re ≤
      (L H (localVec i a α) b (localVec i a α) b).re

def AlphaLimit (i : Fin n) (j : Fin m) (H : State n m) (X T : Vec n m) (r : ℝ) :=
  ∀ (a : Fin n → ℂ) (b : Fin m → ℂ), a i = 0 → b j = 0 → ∀ β : ℂ, β ≠ 0 →
    2 * (star β / β * ((r:ℂ) * phi X a b * star (phi T a (star b)))).re ≤
      (L H a (localVec j b β) a (localVec j b β)).re

theorem on_F {i : Fin n} {j : Fin m} {H : State n m} {X T : Vec n m} {r : ℝ}
    (hb : BetaLimit i j H X T r)
    (a : Fin n → ℂ) (b : Fin m → ℂ) (ha : a i = 0) (hg : b j = 0) :
    0 ≤ (L H a b a b).re ∧
    ((L H a b a b).re = 0 → (r:ℂ) * phi X a b * phi T a (star b) = 0) := by
  let f (α : ℂ) := Pair.prod (localVec i a α) b
  have hc : Continuous f := by
    apply continuous_pi
    intro k
    simp only [f,Pair.prod,localVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop
  have hh : Continuous (fun α => (L H (localVec i a α) b (localVec i a α) b).re) :=
    Complex.continuous_re.comp (continuous_dot hc (continuous_vec continuous_const hc))
  simpa only [localVec_zero] using shrink hh (hb a b ha hg)

theorem limit_impossible {i : Fin n} {j : Fin m} {H : State n m} {X T : Vec n m} {r : ℝ}
    (hb : BetaLimit i j H X T r) (ha : AlphaLimit i j H X T r)
    (hx : Far i j X) (ht : Far i j T) (hu : star X ⬝ᵥ X = 1) (hv : star T ⬝ᵥ T = 1)
    (hh : H.IsHermitian) (hz : H.trace.re ≤ 0) (he : H *ᵥ center i j = 0)
    (hg : partialTranspose H *ᵥ center i j = 0)
    (hdiag : ∀ k, 0 ≤ (H k k).re) : H = 0 ∧ r = 0 := by
  have hd := diagonal_zero hh hz hdiag
  have hf (a : Fin n → ℂ) (b : Fin m → ℂ) (h1 : a i = (0:ℂ)) (h2 : b j = (0:ℂ)) :=
    (on_F hb a b h1 h2).1
  have hr : r = 0 := by
    apply simultaneous hu hv
    intro a b
    have h1 : (mask i*a) i = 0 := by simp [mask]
    have h2 : (mask j*b) j = 0 := by simp [mask]
    have h3 := subblock hh hd hf h1 h2
    have h4 := (on_F hb _ _ h1 h2).2 (by rw [h3,Complex.zero_re])
    have hs : star (mask j*b) = mask j * star b := by
      ext k
      by_cases hk : k = j <;> simp [mask,hk]
    rwa [hs,masked_phi hx,masked_phi ht] at h4
  refine ⟨no_blocks hh hd he hg ?_,hr⟩
  intro a b h
  rcases h with h1|h2
  · by_cases h2 : b j = 0
    · exact hf a b h1 h2
    have h3 := ha a (mask j*b) h1 (by simp [mask]) _ h2
    simpa [hr,localVec_restore] using h3
  · by_cases h1 : a i = 0
    · exact hf a b h1 h2
    have h3 := hb (mask i*a) b (by simp [mask]) h2 _ h1
    simpa [hr,localVec_restore] using h3

end Maximal
end OpenQuantumProblem15
