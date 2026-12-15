module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.Pair

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.Pair

variable {N M : Type} [Fintype N] [Fintype M]

noncomputable def edge (a b : N → ℂ) (c d : M → ℂ) (z : ℂ) (p q : ℝ) :=
  dyad (prod a c - z • prod b d) + p • dyad (prod a d) + q • dyad (prod b c)

theorem dyad_scale {ι : Type} (x : ι → ℂ) (z : ℂ) :
    dyad (z • x) = Complex.normSq z • dyad x := by
  ext i j
  simp [Complex.real_smul,← Complex.mul_conj]
  ring

omit [Fintype N] [Fintype M] in
theorem prod_scale (x : N → ℂ) (y : M → ℂ) (z w : ℂ) :
    prod (z • x) (w • y) = (z*w) • prod x y := by
  funext i
  simp [prod]
  ring

theorem edge_generated (a b : N → ℂ) (c d : M → ℂ) (z : ℂ) (p q : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hz : Complex.normSq z ≤ p*q) :
    Generated (edge a b c d z p q) := by
  rcases hp.eq_or_lt with h|h
  · subst p
    have H := Complex.normSq_nonneg z
    have e : z = 0 := Complex.normSq_eq_zero.mp (by linarith)
    simpa [edge,e] using (atom a c).add ((atom b c).scale q hq)
  let t : ℂ := ↑(Real.sqrt p)
  have ht : Complex.normSq t = p := by
    simp [t,Complex.normSq_ofReal,← pow_two,Real.sq_sqrt hp]
  have hn : t ≠ 0 := fun he => h.ne' (by rw [← ht,he]; simp)
  have he : Complex.normSq (z/t) ≤ q := by
    rw [map_div₀,ht]
    exact (div_le_iff₀ h).mpr (by linarith)
  have h1 : prod a (t • d) = t • prod a d := by
    simpa using prod_scale a d 1 t
  have h2 : prod ((z/t) • b) c = (z/t) • prod b c := by
    simpa using prod_scale b c (z/t) 1
  have T := tile_generated a ((z/t) • b) c (t • d)
  unfold tile at T
  rw [prod_scale,div_mul_cancel₀ _ hn,h1,h2,dyad_scale,dyad_scale,ht] at T
  have H := T.add ((atom b c).scale (q-Complex.normSq (z/t)) (sub_nonneg.mpr he))
  rw [add_assoc _ (Complex.normSq (z/t) • _),← add_smul,add_sub_cancel] at H
  exact H

theorem separable_of_edges {ι : Type} [Fintype ι]
    (R T : Matrix (N × M) (N × M) ℂ) (ht : R.trace = 1) (hT : Generated T)
    (a b : ι → N → ℂ) (c d : ι → M → ℂ) (z : ι → ℂ) (p q w : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hw : ∀ i, 0 ≤ w i)
    (hz : ∀ i, Complex.normSq (z i) ≤ p i*q i)
    (he : R = T + ∑ i, w i • edge (a i) (b i) (c i) (d i) (z i) (p i) (q i)) :
    IsSeparable R := by
  apply Generated.separable _ ht
  rw [he]
  exact hT.add (Generated.sum _ fun i =>
    (edge_generated _ _ _ _ _ _ _ (hp i) (hq i) (hz i)).scale _ (hw i))

end OpenQuantumProblem15.Pair
