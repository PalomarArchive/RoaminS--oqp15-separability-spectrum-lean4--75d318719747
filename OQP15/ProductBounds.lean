module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.ProductCross

@[expose] public section

/- OQP15.ProductSquares -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Maximal
open PurityContact Compress
variable {n m : ℕ}

noncomputable def localVec (i : Fin n) (a : Fin n → ℂ) (α : ℂ) := a + α • axis i

theorem phi_far {X : Vec n m} {i j} (hx : Far i j X) (a b α β) :
    phi X (localVec i a α) (localVec j b β) = phi X a b := by
  have he (y) : phi X (axis i) y = 0 := by
    simp [phi,axis,Pair.prod,dotProduct,Fintype.sum_prod_type,Pi.single_apply,ite_mul,
      mul_ite,hx.1]
  have hg (x) : phi X x (axis j) = 0 := by
    simp [phi,axis,Pair.prod,dotProduct,Fintype.sum_prod_type,Pi.single_apply,mul_ite,hx.2]
  unfold localVec
  have hh (y) : phi X (a + α • axis i) y = phi X a y := by
    simpa only [one_smul,one_mul,he,mul_zero,add_zero] using phi_mix X a (axis i) y 1 α
  rw [hh,phi_right,hg,mul_zero,add_zero]

theorem phi_shift {X : Vec n m} {i j} (hx : Far i j X)
    {a : Fin n → ℂ} {b : Fin m → ℂ} (ha : a i = (0:ℂ)) (hb : b j = (0:ℂ)) (α β) :
    phi (center i j + X) (localVec i a α) (localVec j b β) = α*β + phi X a b := by
  unfold phi
  rw [star_add,add_dotProduct,coordinate]
  have he : Pair.prod (localVec i a α) (localVec j b β) (i,j) = α*β := by
    simp [Pair.prod,localVec,axis,ha,hb]
  rw [he]
  exact congrArg (α*β + ·) (phi_far hx a b α β)

theorem star_local (i : Fin n) (a : Fin n → ℂ) (α : ℂ) :
    star (localVec i a α) = localVec i (star a) (star α) := by
  have h : star (axis i) = axis i := by
    ext k
    simp [axis,Pi.single_apply,apply_ite (star : ℂ → ℂ)]
  rw [localVec,star_add,star_smul,h]
  rfl

theorem proj_test (v : Vec n m) (x y) :
    L (proj v) x y x y = norm2 (phi v x y) := by
  have he : star (star (Pair.prod x y) ⬝ᵥ v) = phi v x y := by
    simp only [phi,dotProduct,star_sum,star_mul,Pi.star_apply,star_star]
  rw [proj,dyad_L,← he,norm2,norm2,star_star,mul_comm]

theorem local_test {X T : Vec n m} {i j} (hx : Far i j X) (ht : Far i j T)
    {a : Fin n → ℂ} {b : Fin m → ℂ} (ha : a i = 0) (hb : b j = 0) (α β)
    {W : State n m} (hw : IsProductPositive W) :
    let E := remnant i j W X T
    let x := localVec i a α
    let y := localVec j b β
    (norm2 (α*β) - norm2 (α*β+phi X a b) - norm2 (α*star β+phi T a (star b))).re ≤
      (L E x y x y).re := by
  let x := localVec i a α
  let y := localVec j b β
  have hz : phi (center i j) x y = α*β := by
    rw [phi,coordinate]
    simp [x,y,Pair.prod,localVec,axis,ha,hb]
  have he : L (remnant i j W X T) x y x y =
      L W x y x y - L (proj (center i j+X)) x y x y -
      L (partialTranspose (proj (center i j+T))) x y x y + L (proj (center i j)) x y x y := by
    simp only [L,remnant,add_mulVec,sub_mulVec,dotProduct_add,dotProduct_sub]
  dsimp only
  rw [he,transpose_L,proj_test,proj_test,proj_test,hz,star_local,phi_shift hx ha hb,
    phi_shift ht ha (show star b j = 0 by simp [hb])]
  simp only [Complex.sub_re,Complex.add_re]
  have hp : 0 ≤ (L W x y x y).re := hw.2 _ _
  linarith only [hp]

end Maximal
end OpenQuantumProblem15

end

/- OQP15.ProductBounds -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Maximal
open PurityContact Compress
variable {n m : ℕ}

noncomputable def lower (u v α β : ℂ) :=
  norm2 (α*β) - norm2 (α*β+u) - norm2 (α*star β+v)

noncomputable def betaTest (u v α : ℂ) := -(u/α)-star v/star α
noncomputable def alphaTest (u v β : ℂ) := -(u/β)-v/star β

theorem lower_beta (u v α : ℂ) (ha : α ≠ 0) :
    (lower u v α (betaTest u v α)).re = 2 * (star α / α * u * v).re := by
  let c := star α / α * u * v
  have hs := star_ne_zero.mpr ha
  have he : lower u v α (betaTest u v α) = c + star c := by
    simp only [lower,norm2,betaTest,c,star_sub,star_neg,star_mul,star_add,star_star,star_div₀]
    field_simp
    ring
  rw [he,Complex.add_re,Complex.star_def,Complex.conj_re]
  exact (two_mul _).symm

theorem lower_alpha (u v β : ℂ) (hb : β ≠ 0) :
    (lower u v (alphaTest u v β) β).re = 2 * (star β / β * u * star v).re := by
  let c := star β / β * u * star v
  have hs := star_ne_zero.mpr hb
  have he : lower u v (alphaTest u v β) β = c + star c := by
    simp only [lower,norm2,alphaTest,c,star_sub,star_neg,star_mul,star_add,star_star,star_div₀]
    field_simp
    ring
  rw [he,Complex.add_re,Complex.star_def,Complex.conj_re]
  exact (two_mul _).symm

theorem beta_bound {X T : Vec n m} {i j} (hx : Far i j X) (ht : Far i j T)
    {a : Fin n → ℂ} {b : Fin m → ℂ} (ha : a i = 0) (hb : b j = 0)
    {α : ℂ} (hα : α ≠ 0) {W : State n m} (hw : IsProductPositive W) :
    let E := remnant i j W X T
    let u := phi X a b
    let v := phi T a (star b)
    2 * (star α / α * u * v).re ≤
      (form E (Pair.prod (localVec i a α) (localVec j b (betaTest u v α)))).re := by
  dsimp only
  rw [← lower_beta _ _ _ hα]
  exact local_test hx ht ha hb _ _ hw

theorem alpha_bound {X T : Vec n m} {i j} (hx : Far i j X) (ht : Far i j T)
    {a : Fin n → ℂ} {b : Fin m → ℂ} (ha : a i = 0) (hb : b j = 0)
    {β : ℂ} (hβ : β ≠ 0) {W : State n m} (hw : IsProductPositive W) :
    let E := remnant i j W X T
    let u := phi X a b
    let v := phi T a (star b)
    2 * (star β / β * u * star v).re ≤
      (form E (Pair.prod (localVec i a (alphaTest u v β)) (localVec j b β))).re := by
  dsimp only
  rw [← lower_alpha _ _ _ hβ]
  exact local_test hx ht ha hb _ _ hw

end Maximal
end OpenQuantumProblem15

end
