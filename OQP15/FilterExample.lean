module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.Contact
public import OQP15.Frobenius

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace LocalExample

abbrev J := Fin 3 × Fin 3
noncomputable def A : Matrix (Fin 3) (Fin 3) ℂ :=
  diagonal (fun i => if i = 0 then 3 else 1)
noncomputable def D : Matrix (Fin 3) (Fin 3) ℂ :=
  diagonal (fun i => if i = 0 then 9/11 else 1/11)
noncomputable def R : Matrix J J ℂ := (1/9 : ℂ) • 1
noncomputable def v (i : J) : ℂ :=
  if i = (0,0) then 1 else if i = (1,1) then -2 else 0
noncomputable def T : Matrix J J ℂ := vecMulVec v (star v)
noncomputable def U : Matrix J J ℂ := 1 - (2/5 : ℂ) • T

theorem unitary : U ∈ Matrix.unitaryGroup J ℂ := by
  have hn : star v ⬝ᵥ v = 5 := by
    norm_num [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_succ,v,map_ofNat]
  have ht : T * T = (5 : ℂ) • T := by
    ext i j
    change (∑ k, (v i * star (v k)) * (v k * star (v j))) =
      (5 : ℂ) * (v i * star (v j))
    rw [← hn]
    simp only [dotProduct, Pi.star_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hs : star T = T := (posSemidef_vecMulVec_self_star v).isHermitian.eq
  apply Matrix.mem_unitaryGroup_iff.mpr
  rw [U, star_sub, star_one, star_smul, hs, sub_mul, one_mul, mul_sub, mul_one,
    Matrix.smul_mul, Matrix.mul_smul, ht, smul_smul, smul_smul]
  norm_num
  module

theorem density : IsDensityMatrix D := by
  constructor
  · apply posSemidef_diagonal_iff.mpr
    intro i
    split <;> norm_num [Complex.nonneg_iff]
  · norm_num [D, Matrix.trace, Fin.sum_univ_succ]

theorem filtered :
    let F := (A ⊗ₖ A) * R * star (A ⊗ₖ A)
    F.trace⁻¹ • F = D ⊗ₖ D := by
  have ha : A * star A = (11 : ℂ) • D := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A,D,Matrix.star_eq_conjTranspose,Matrix.mul_apply,Fin.sum_univ_succ,
        Matrix.diagonal_apply,map_ofNat]
  have h : (A ⊗ₖ A) * R * star (A ⊗ₖ A) = (121/9 : ℂ) • (D ⊗ₖ D) := by
    rw [R, Matrix.mul_smul, mul_one, Matrix.smul_mul, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.star_eq_conjTranspose, ha, Matrix.smul_kronecker, Matrix.kronecker_smul,
      smul_smul, smul_smul]
    norm_num
  dsimp only
  rw [h, Matrix.trace_smul,Matrix.trace_kronecker,density.2,smul_smul]
  norm_num

set_option maxHeartbeats 1600000 in
theorem fails : ¬ IsAbsolutelyPPT (D ⊗ₖ D) := by
  intro h
  let z : J → ℂ := fun i => if i = (0,1) then 1 else if i = (1,0) then -1 else 0
  have hp := Complex.nonneg_iff.mp ((h U unitary).dotProduct_mulVec_nonneg z)
  have he : star z ⬝ᵥ (partialTranspose (U * (D ⊗ₖ D) * star U)).mulVec z =
      (-294/605 : ℂ) := by
    norm_num [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_succ,z,
      partialTranspose]
    norm_num [U, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_succ, T, vecMulVec_apply, v, D,
      Matrix.diagonal_apply, Matrix.one_apply,map_ofNat]
  rw [he] at hp
  norm_num at hp

end LocalExample
open LocalExample

theorem sinkhorn_breaks_appt_3x3 :
    ∃ (ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)
      (A B : Matrix (Fin 3) (Fin 3) ℂ),
      IsDensityMatrix ρ ∧ IsAbsolutelyPPT ρ ∧
      A.det ≠ 0 ∧ B.det ≠ 0 ∧
      let σ := (((A ⊗ₖ B) * ρ * star (A ⊗ₖ B)).trace)⁻¹ • ((A ⊗ₖ B) * ρ * star (A ⊗ₖ B))
      IsDensityMatrix σ ∧ IsSeparable σ ∧ ¬ IsAbsolutelyPPT σ := by
  have hr : IsDensityMatrix R := by
    refine ⟨Matrix.PosSemidef.one.smul (show (0:ℂ) ≤ 1/9 by norm_num [Complex.nonneg_iff]),?_⟩
    norm_num [R,Matrix.trace_smul,Matrix.trace_one,LocalExample.J]
  have hp : IsAbsolutelyPPT R := by
    apply IsAbsolutelySeparable.appt
    apply separability_from_spectrum.variants.purity 3 3 R hr
    norm_num [R,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_one,LocalExample.J]
  have ha : A.det ≠ 0 := by norm_num [A,Matrix.det_diagonal,Fin.prod_univ_succ]
  refine ⟨R,A,A,hr,hp,ha,ha,?_⟩
  dsimp only
  rw [filtered]
  refine ⟨⟨density.1.kronecker density.1,by rw [trace_kronecker,density.2,one_mul]⟩,
    ⟨1,fun _ => 1,fun _ => D,fun _ => D,fun _ => le_rfl.trans zero_le_one,
      by simp,fun _ => density,fun _ => density,by simp⟩,fails⟩

end OpenQuantumProblem15
