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

theorem minor_exists {V : Vec n m} (hv : star V ⬝ᵥ V = 1) :
    ¬ ∀ a b, phi V a b = 0 := by
  intro h
  have he : V = 0 := by
    funext ⟨k,l⟩
    exact star_eq_zero.mp ((phi_axis V k l).symm.trans (h _ _))
  simp [he] at hv

theorem simultaneous {X T : Vec n m} (hx : star X ⬝ᵥ X = 1) (ht : star T ⬝ᵥ T = 1)
    {r : ℝ} (h : ∀ a b, (r:ℂ) * phi X a b * phi T a (star b) = 0) : r = 0 := by
  by_contra hn
  have ha (V : Vec n m) (x b c) : phi V x (b+c) = phi V x b + phi V x c := by
    simpa only [one_smul,one_mul] using phi_right V x b c 1
  have hu := uniform_choice (phi X) (fun a b => phi T a (star b)) (phi_add X)
    (fun _ _ _ => phi_add _ _ _ _) (ha X)
    (fun a b c => by rw [star_add,ha])
    (fun a b => mul_eq_zero.mp ((mul_eq_zero.mp (by rw [← mul_assoc]; exact h a b :
      (r:ℂ) * (phi X a b * phi T a (star b)) = 0)).resolve_left (Complex.ofReal_ne_zero.mpr hn)))
  rcases hu with hl|hr
  · exact minor_exists hx hl
  · apply minor_exists ht
    intro a b
    simpa only [star_star] using hr a (star b)

theorem localVec_zero (i : Fin n) (a : Fin n → ℂ) : localVec i a 0 = a := by
  simp [localVec]

theorem localVec_restore (i : Fin n) (x : Fin n → ℂ) :
    localVec i (mask i * x) (x i) = x := by
  ext k
  by_cases h : k = i
  · subst k; simp [localVec,mask,axis]
  simp [localVec,mask,axis,h]

theorem masked_phi {X : Vec n m} {i j} (hx : Far i j X) (a b) :
    phi X (mask i*a) (mask j*b) = phi X a b := by
  have he := phi_far hx (mask i*a) (mask j*b) (a i) (b j)
  rw [localVec_restore,localVec_restore] at he
  exact he.symm

end Maximal
end OpenQuantumProblem15
