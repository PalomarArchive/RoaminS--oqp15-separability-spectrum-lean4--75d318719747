module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.SchmidtProjection
public import OQP15.SchmidtColumns

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Schmidt
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra
variable {n m : ℕ} {R H : State n m} {v : Vec n m}

variable {e : Fin n ↪ Fin m} {s : Fin n → ℝ} {x y : Vec n m} {d : ℝ} {i j k l : Fin n}

theorem left_reduce (h : Boundary R (diagV e s)) : P e * R * P e = P e * R := by
  ext ⟨i,a⟩ ⟨j,b⟩ : 2
  rw [P,mul_diagonal,diagonal_mul]
  by_cases hb : b ∈ Set.range e
  · obtain ⟨k,rfl⟩ := hb
    by_cases ha : a ∈ Set.range e
    · obtain ⟨l,rfl⟩ := ha
      simp [patch_in]
    have hn (r) : a ≠ e r := fun he => ha ⟨r,he.symm⟩
    simp [entry_R h,hn]
  simp [patch_out hb]

theorem right_reduce (h : Boundary R (diagV e s)) : P e * R * P e = R * P e := by
  have he := congrArg Matrix.conjTranspose (left_reduce h)
  rwa [conjTranspose_mul,conjTranspose_mul,(P_herm e).eq,h.2.1.1.isHermitian.eq,
    ← Matrix.mul_assoc] at he

theorem trace_split (e : Fin n ↪ Fin m) (H : State n m) :
    H.trace = (P e * H).trace + ∑ i, ∑ j, H (i,e j) (i,e j) := by
  simp only [Matrix.trace,Matrix.diag,Fintype.sum_prod_type,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have he (j) : H (i,e j) (i,e j) =
      ∑ b : Fin m, if e j = b then H (i,b) (i,b) else 0 := by simp
  simp only [he]
  rw [Finset.sum_comm (f:=fun j b => if e j = b then H (i,b) (i,b) else 0),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [P,diagonal_mul]
  by_cases hb : b ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hb
    simp [patch_in]
  have hn (j) : e j ≠ b := fun he => hb ⟨j,he⟩
  simp [patch_out hb,hn]

theorem cut_trace (h : Boundary R (diagV e s)) (H : State n m) :
    (H*R).trace = (P e*H*P e*R).trace + ∑ i, ∑ j, (H*R) (i,e j) (i,e j) := by
  have hh : (P e*H*P e*R).trace = (P e*(H*R)).trace := by
    rw [Matrix.mul_assoc,trace_mul_cycle,right_reduce h,
      trace_mul_cycle,trace_mul_cycle,Matrix.mul_assoc]
  rw [hh]
  exact trace_split _ _

end Schmidt

end OpenQuantumProblem15
