module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.Weighted
public import OQP15.Orbit

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.Pair

variable {N M : Type} [Fintype N] [Fintype M] [DecidableEq N] [DecidableEq M]

theorem generated_identity :
    Generated (1 : Matrix (N × M) (N × M) ℂ) := by
  let a (i : N) : N → ℂ := fun j => if i=j then 1 else 0
  let b (i : M) : M → ℂ := fun j => if i=j then 1 else 0
  have E : (1 : Matrix (N × M) (N × M) ℂ) =
      ∑ i : N, ∑ j : M, dyad (prod (a i) (b j)) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    by_cases h : i=k <;> by_cases g : j=l <;>
      simp [Matrix.sum_apply,Matrix.one_apply,prod,a,b,h,g,ite_mul,mul_ite]
  rw [E]
  exact Generated.sum _ fun i => Generated.sum _ fun j => atom _ _

omit [DecidableEq N] [DecidableEq M] in
theorem matrix_completion (a b e : N → ℂ) (c d f : M → ℂ)
    (s t : ℂ) (hs : s ≠ 0) (ht : t ≠ 0)
    (Y R : Matrix (N × M) (N × M) ℂ)
    (h : Generated (R + Y -
      ((Complex.normSq s/Complex.normSq t) • dyad (prod a d) +
      (Complex.normSq t/Complex.normSq s) • dyad (prod b c) +
      Complex.normSq s • dyad (prod a f) +
      Complex.normSq t • dyad (prod b f) +
      (Complex.normSq s)⁻¹ • dyad (prod e c) +
      (Complex.normSq t)⁻¹ • dyad (prod e d)))) :
    Generated (R + (dyad (prod a c + prod b d + prod e f) + Y)) := by
  have H := h.add (weighted_triple a b e c d f s t hs ht)
  apply Eq.mp _ H
  congr 1
  abel

theorem ray_generated (P : Matrix (N × M) (N × M) ℂ)
    (c x : ℝ) (hc : 0 < c) (hs : 2*c^2=1) (hx : 0 ≤ x) (hb : x^2 ≤ 2)
    (h : Generated (c • (1 : Matrix (N × M) (N × M) ℂ) + P)) :
    Generated ((1 : Matrix (N × M) (N × M) ℂ) + x • P) := by
  have he : 0 ≤ 1-x*c := by
    simpa [sub_eq_add_neg] using Orbit.endpoint (-c) 0 c x hc hs hx hb (by simp)
  have H := (generated_identity.scale _ he).add (h.scale _ hx)
  rw [smul_add,smul_smul,← add_assoc,← add_smul,sub_add_cancel,one_smul] at H
  exact H

theorem ray_absolute (P : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)
    (c x : ℝ) (hc : 0 < c) (hs : 2*c^2=1) (hx : 0 ≤ x) (hb : x^2 ≤ 2)
    (hp : P.trace = 2)
    (h : ∀ U ∈ Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ,
      Generated (c • (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) + U*P*star U)) :
    IsAbsolutelySeparable ((9+2*x)⁻¹ • ((1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) + x • P)) := by
  intro U hU
  have he : U * star U = 1 := hU.2
  have ht : star U * U = 1 := hU.1
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.mul_one,
    Matrix.add_mul,he,Matrix.mul_smul,Matrix.smul_mul]
  apply Generated.separable
  · exact (ray_generated _ c x hc hs hx hb (h U hU)).scale _ (by positivity)
  · have tr : (U*P*star U).trace = 2 := by
      rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,ht,Matrix.one_mul,hp]
    rw [Matrix.trace_smul,Matrix.trace_add,Matrix.trace_one,Matrix.trace_smul,tr]
    have hn : (9:ℂ)+2*(x:ℂ) ≠ 0 := by
      exact_mod_cast (show (9:ℝ)+2*x ≠ 0 by positivity)
    norm_num [Complex.real_smul,Fintype.card_prod]
    field_simp

end OpenQuantumProblem15.Pair
