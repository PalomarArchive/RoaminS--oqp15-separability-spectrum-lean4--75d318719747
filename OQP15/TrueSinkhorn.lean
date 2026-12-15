module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.GB.Purity
public import OQP15.Contact

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix

namespace OpenQuantumProblem15
namespace TrueSinkhorn

noncomputable section

abbrev Idx := Fin 3 × Fin 3
abbrev Mat := Matrix Idx Idx ℂ
abbrev LocalMat := Matrix (Fin 3) (Fin 3) ℂ

def z (i : Idx) : ℝ :=
  ![![8,7,15], ![14,15,1], ![8,8,14]] i.1 i.2

def y (i : Idx) : ℝ :=
  z i * (![5,4,5] i.1 : ℝ)^2 * (![4,4,3] i.2 : ℝ)^2

def state (p : Idx → ℝ) : Mat := diagonal (fun i => (p i : ℂ))
def rho : Mat := state (fun i => y i / 26493)
def sigma : Mat := state (fun i => z i / 90)
def A : LocalMat := diagonal ![4,5,4]
def B : LocalMat := diagonal ![3,3,4]

theorem diagonal_sep (p : Idx → ℝ) (hp : ∀ i, 0 ≤ p i)
    (ht : (state p).trace = 1) : IsSeparable (state p) := by
  let e : Fin 3 → Fin 3 → ℂ := fun i j => if j = i then 1 else 0
  let f : Idx → Idx → ℂ := fun i => Pair.prod (e i.1) (e i.2)
  have he (i j : Idx) : f i j = if j = i then 1 else 0 := by
    rcases i with ⟨i,k⟩
    rcases j with ⟨j,l⟩
    simp [f,Pair.prod,e]
    split_ifs <;> simp_all
  have E : state p = ∑ i, p i • Pair.dyad (f i) := by
    ext i j
    rw [Matrix.sum_apply, Finset.sum_eq_single i]
    · simp [state, diagonal_apply, Matrix.smul_apply, he, Complex.real_smul, eq_comm]
    · intro k _ hki
      simp [Matrix.smul_apply, he, Ne.symm hki]
    · simp
  apply Pair.Generated.separable _ ht
  rw [E]
  exact Pair.Generated.sum _ fun i =>
    (Pair.atom (e i.1) (e i.2)).scale _ (hp i)

theorem rho_density : IsDensityMatrix rho := by
  constructor
  · rw [rho,state]
    apply PosSemidef.diagonal
    intro i
    apply Complex.zero_le_real.mpr
    rcases i with ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> norm_num [y,z]
  · norm_num [rho,state,trace,diag,y,z,Fintype.sum_prod_type,Fin.sum_univ_succ]

theorem rho_purity : (rho * rho).trace.re = 87484517 / 701879049 := by
  have he : (rho * rho).trace = ((87484517 / 701879049 : ℝ) : ℂ) := by
    rw [rho,state,diagonal_mul_diagonal]
    norm_num [trace,diag,y,z,Fintype.sum_prod_type,Fin.sum_univ_succ]
  rw [he,Complex.ofReal_re]

theorem rho_as : IsAbsolutelySeparable rho := by
  apply separability_from_spectrum.variants.purity 3 3 rho rho_density
  rw [rho_purity]
  norm_num

theorem sigma_trace : sigma.trace = 1 := by
  norm_num [sigma,state,trace,diag,z,Fintype.sum_prod_type,Fin.sum_univ_succ]

theorem sigma_sep : IsSeparable sigma := by
  refine diagonal_sep (fun i => z i / 90) ?_ sigma_trace
  rintro ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> norm_num [z]

theorem marginal_left (i j : Fin 3) :
    (∑ k : Fin 3, sigma (i,k) (j,k)) = if i = j then (1/3 : ℂ) else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [sigma,state,diagonal_apply,z,Fin.sum_univ_succ]

theorem marginal_right (i j : Fin 3) :
    (∑ k : Fin 3, sigma (k,i) (k,j)) = if i = j then (1/3 : ℂ) else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [sigma,state,diagonal_apply,z,Fin.sum_univ_succ]

theorem detA : A.det = 80 := by
  norm_num [A,det_diagonal,Fin.prod_univ_succ]

theorem detB : B.det = 36 := by
  norm_num [B,det_diagonal,Fin.prod_univ_succ]

def weight (i : Idx) : ℂ := ![4,5,4] i.1 * ![3,3,4] i.2

theorem tensor_eq : A ⊗ₖ B = diagonal weight := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [A,B,weight,diagonal_apply]
  split_ifs <;> simp_all

theorem raw_eq :
    (A ⊗ₖ B) * rho * star (A ⊗ₖ B) = (1728000/8831 : ℂ) • sigma := by
  rw [tensor_eq]
  change diagonal weight * rho * (diagonal weight)ᴴ = _
  rw [rho,state,diagonal_conjTranspose,diagonal_mul_diagonal,diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    rcases i with ⟨i,j⟩
    fin_cases i <;> fin_cases j <;>
      norm_num [sigma,state,Matrix.smul_apply,weight,y,z,Complex.star_def,map_ofNat]
  · simp [sigma,state,h]

theorem balanced_eq :
    (((A ⊗ₖ B) * rho * star (A ⊗ₖ B)).trace)⁻¹ •
      ((A ⊗ₖ B) * rho * star (A ⊗ₖ B)) = sigma := by
  rw [raw_eq,trace_smul,sigma_trace,smul_eq_mul,mul_one,smul_smul,
    inv_mul_cancel₀ (by norm_num : (1728000/8831 : ℂ) ≠ 0),one_smul]

/-- Row permutation 2,5,3,0,1,4,6,7,8 followed by the (3,4,5) rotation. -/
def U : Mat := fun i j =>
  let e : Idx → ℂ := fun k => if j = k then 1 else 0
  ![![3/5 * e (0,2) - 4/5 * e (0,1), e (1,2), e (1,0)],
    ![e (0,0), 4/5 * e (0,2) + 3/5 * e (0,1), e (1,1)],
    ![e (2,0), e (2,1), e (2,2)]] i.1 i.2

set_option maxHeartbeats 8000000 in
theorem orthogonal : U ∈ Matrix.unitaryGroup Idx ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change U * Uᴴ = 1
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [Matrix.mul_apply,Matrix.one_apply,U,Fintype.sum_prod_type,
      Fin.sum_univ_succ,Complex.star_def,map_ofNat]

def v : Idx → ℂ := fun i =>
  if i = (0,1) then 4 else if i = (1,0) then -1 else 0

theorem test_formula (M : Mat) :
    star v ⬝ᵥ M *ᵥ v =
      4*(4*M (0,1) (0,1)-M (0,1) (1,0)) -
        (4*M (1,0) (0,1)-M (1,0) (1,0)) := by
  norm_num [v,dotProduct,mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,Complex.star_def,map_ofNat]
  ring

set_option maxHeartbeats 1200000 in
theorem negative :
    star v ⬝ᵥ (partialTranspose (U * sigma * star U)) *ᵥ v = (-28/375 : ℂ) := by
  rw [test_formula]
  change 4*(4*(U * sigma * Uᴴ) (0,1) (0,1) - (U * sigma * Uᴴ) (0,0) (1,1)) -
    (4*(U * sigma * Uᴴ) (1,1) (0,0) - (U * sigma * Uᴴ) (1,0) (1,0)) = _
  have entry (i j : Idx) : (U * sigma * Uᴴ) i j =
      ∑ k, (U i k * ((z k / 90 : ℝ) : ℂ)) * star (U j k) := by
    simp [Matrix.mul_apply, sigma, state, diagonal_apply]
  norm_num [entry,z,U,Fintype.sum_prod_type,Fin.sum_univ_succ,Complex.star_def,map_ofNat]

theorem sigma_not_appt : ¬ IsAbsolutelyPPT sigma := by
  intro h
  have hq := Matrix.PosSemidef.dotProduct_mulVec_nonneg (h U orthogonal) v
  rw [negative] at hq
  have hn := (Complex.nonneg_iff.mp hq).1
  norm_num [Complex.div_re,Complex.normSq_apply] at hn

end
end TrueSinkhorn

open TrueSinkhorn in
/-- Invertible local balancing of an absolutely separable input can destroy APPT. -/
theorem sinkhorn_balanced_breaks_appt_3x3 :
    ∃ (ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)
      (A B : Matrix (Fin 3) (Fin 3) ℂ),
      IsDensityMatrix ρ ∧ IsAbsolutelySeparable ρ ∧ IsAbsolutelyPPT ρ ∧
      A.det ≠ 0 ∧ B.det ≠ 0 ∧
      let σ := (((A ⊗ₖ B) * ρ * star (A ⊗ₖ B)).trace)⁻¹ • ((A ⊗ₖ B) * ρ * star (A ⊗ₖ B))
      IsDensityMatrix σ ∧
      (∀ i j : Fin 3, (∑ k : Fin 3, σ (i, k) (j, k)) = if i = j then (1 / 3 : ℂ) else 0) ∧
      (∀ i j : Fin 3, (∑ k : Fin 3, σ (k, i) (k, j)) = if i = j then (1 / 3 : ℂ) else 0) ∧
      IsSeparable σ ∧ ¬ IsAbsolutelyPPT σ := by
  refine ⟨rho,A,B,rho_density,rho_as,rho_as.appt,?_,?_,?_⟩
  · rw [detA]
    norm_num
  · rw [detB]
    norm_num
  · dsimp only
    rw [balanced_eq]
    exact ⟨⟨sigma_sep.positive,sigma_trace⟩,marginal_left,marginal_right,sigma_sep,
      sigma_not_appt⟩

end OpenQuantumProblem15
