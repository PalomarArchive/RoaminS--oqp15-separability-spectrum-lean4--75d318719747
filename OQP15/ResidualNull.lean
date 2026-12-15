module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.ProductResidual

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Maximal
open PurityContact Compress
variable {n m : ℕ}

theorem pt_invol (A : State n m) : partialTranspose (partialTranspose A) = A := rfl

theorem pt_add (A B : State n m) :
    partialTranspose (A+B) = partialTranspose A + partialTranspose B := rfl

theorem pt_sub (A B : State n m) :
    partialTranspose (A-B) = partialTranspose A - partialTranspose B := rfl

theorem pt_smul (A : State n m) (t : ℂ) :
    partialTranspose (t • A) = t • partialTranspose A := rfl

theorem pt_axis (i : Fin n) (j : Fin m) :
    partialTranspose (proj (center i j)) = proj (center i j) := by
  ext ⟨k,l⟩ ⟨r,s⟩ : 2
  simp only [partialTranspose,proj,vecMulVec_apply,Pi.star_apply,center,Pi.single_apply,
    Prod.mk.injEq,apply_ite (star : ℂ → ℂ),star_one,star_zero]
  split_ifs <;> simp_all

theorem residual_null {W : State n m} {i : Fin n} {j : Fin m} (hw : W.IsHermitian)
    (hp : Peaked W i j) (hc : W (i,j) (i,j) = 1) :
    let e := center i j
    let E := remnant i j W (W *ᵥ e - e) (partialTranspose W *ᵥ e - e)
    E *ᵥ e = 0 ∧ partialTranspose E *ᵥ e = 0 := by
  obtain ⟨hx,ht⟩ := far_col hw hp hc
  have hh : proj (center i j) *ᵥ center i j = center i j := by
    rw [proj,dyad_vec,center_unit,one_smul]
  dsimp only [remnant]
  constructor
  · rw [add_mulVec,sub_mulVec,sub_mulVec,proj_col hx,pt_proj_col ht,hh]
    abel
  · rw [pt_add,pt_sub,pt_sub,pt_invol,pt_axis,add_mulVec,sub_mulVec,sub_mulVec,
      pt_proj_col hx,proj_col ht,hh]
    abel

theorem proj_hermitian (v : Vec n m) : (proj v).IsHermitian :=
  (posSemidef_vecMulVec_self_star v).isHermitian

theorem pt_hermitian {W : State n m} (hw : W.IsHermitian) : (partialTranspose W).IsHermitian := by
  ext i j : 2
  exact hw.apply (i.1,j.2) (j.1,i.2)

theorem residual_hermitian {W : State n m} (hw : W.IsHermitian) (i j x t) :
    (remnant i j W x t).IsHermitian :=
  ((hw.sub (proj_hermitian _)).sub (pt_hermitian (proj_hermitian _))).add (proj_hermitian _)

end Maximal
end OpenQuantumProblem15
