module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.ProductError

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Maximal
open PurityContact Compress
variable {n m : ℕ}

noncomputable def size (x : Vec n m) := Real.sqrt (∑ k, ‖x k‖^2)

theorem size_pos {x : Vec n m} (hx : x ≠ 0) : 0 < size x :=
  Real.sqrt_pos.mpr (Bridge.sum_norm_sq_pos hx)

theorem size_sq (x : Vec n m) : ((size x:ℝ):ℂ)^2 = star x ⬝ᵥ x := by
  rw [mass,← Complex.ofReal_pow,size,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

theorem far_direction (hn : 2 ≤ n) (hm : 2 ≤ m)
    {i : Fin n} {j : Fin m} {x : Vec n m} (hx : Far i j x) :
    ∃ X : Vec n m, Far i j X ∧ star X ⬝ᵥ X = 1 ∧ x = (size x:ℂ) • X := by
  by_cases hz : x = 0
  · subst x
    let k : Fin n := if i.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
    let l : Fin m := if j.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
    have hk : i ≠ k := by intro h; have h' := congrArg Fin.val h; unfold k at h'; split at h' <;> simp only at h' <;> omega
    have hl : j ≠ l := by intro h; have h' := congrArg Fin.val h; unfold l at h'; split at h' <;> simp only at h' <;> omega
    refine ⟨center k l,⟨?_,?_⟩,center_unit _ _,?_⟩
    · intro s; simp [center,hk]
    · intro r; simp [center,hl]
    · simp [size]
  have he := Complex.ofReal_ne_zero.mpr (size_pos hz).ne'
  let X := (size x:ℂ)⁻¹ • x
  refine ⟨X,⟨?_,?_⟩,?_,?_⟩
  · intro l; simp [X,hx.1]
  · intro k; simp [X,hx.2]
  · unfold X
    rw [star_smul,smul_dotProduct,dotProduct_smul,← size_sq,smul_eq_mul,smul_eq_mul,
      star_inv₀,Complex.star_def,Complex.conj_ofReal]
    field_simp
  · unfold X
    rw [smul_smul,mul_inv_cancel₀ he,one_smul]

theorem residual_diag {i : Fin n} {j : Fin m} {W : State n m} {x t : Vec n m}
    (hw : IsProductPositive W) (hc : W (i,j) (i,j) = 1) (hx : Far i j x) (ht : Far i j t)
    (k : Fin n) (l : Fin m) (hk : k = i ∨ l = j) :
    0 ≤ (remnant i j W x t (k,l) (k,l)).re := by
  have hh : 0 ≤ (W (k,l) (k,l)).re := by
    have h : 0 ≤ (L W (axis k) (axis l) (axis k) (axis l)).re := hw.2 _ _
    rwa [entry] at h
  have he : x (k,l) = 0 ∧ t (k,l) = 0 := by
    rcases hk with rfl|rfl
    · exact ⟨hx.1 _,ht.1 _⟩
    exact ⟨hx.2 _,ht.2 _⟩
  by_cases ha : (k,l) = (i,j)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj ha
    simp [remnant,partialTranspose,proj,vecMulVec_apply,he.1,he.2,center,hc]
  simpa [remnant,partialTranspose,proj,vecMulVec_apply,he.1,he.2,center,
    Pi.single_eq_of_ne ha] using hh

end Maximal
end OpenQuantumProblem15
