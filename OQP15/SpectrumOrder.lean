module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.SpectrumSort

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace SpectrumTest

open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {D r : ℕ}

omit [Fintype ι] in
theorem head_max (S H : Finset ι) (hc : S.card = H.card) (f : ι → ℝ)
    (t : ℝ) (hh : ∀ i ∈ H, t ≤ f i) (hs : ∀ i ∉ H, f i ≤ t) :
    ∑ i ∈ S, f i ≤ ∑ i ∈ H, f i := by
  have he : (S \ H).card = (H \ S).card := by
    rw [card_sdiff,card_sdiff,inter_comm,hc]
  have h1 := sum_le_sum (s:=S \ H) fun i hi => hs i (mem_sdiff.mp hi).2
  have h2 := sum_le_sum (s:=H \ S) fun i hi => hh i (mem_sdiff.mp hi).1
  rw [sum_const,he] at h1
  rw [sum_const] at h2
  have de (A B : Finset ι) : (∑ i ∈ A \ B, f i)+(∑ i ∈ A ∩ B, f i) = ∑ i ∈ A, f i := by
    have hu : A \ B ∪ A ∩ B = A := by ext i; simp
    rw [← sum_union (by rw [disjoint_left]; intro i hi hj; exact (mem_sdiff.mp hi).2 (mem_inter.mp hj).2),hu]
  have e := de S H
  have e' := de H S
  rw [inter_comm] at e'
  linarith only [e,e',h1.trans h2]

theorem bound_tail (v : ℕ → ι) (d : ι → ℝ)
    (hv : Set.InjOn v (Set.Iio D)) (ho : ∀ i j, i ≤ j → j < D → d (v j) ≤ d (v i))
    (hall : ∀ a, ∃ i < D, v i = a) (hc : Fintype.card ι = D) (hr : r < D) :
    let S := ((range r).image v)ᶜ
    ∀ i < r, (∑ j ∈ S, d j) / S.card ≤ d (v i) := by
  let S := ((range r).image v)ᶜ
  obtain ⟨hs,he⟩ := tail v hv hc hr
  dsimp only
  intro i hi
  have hp : (0:ℝ) < S.card := by
    exact_mod_cast (show 0 < S.card by rw [show S.card = D-r from hs]; omega)
  apply (div_le_iff₀ hp).mpr
  have hl (a : ι) (ha : a ∈ S) : d a ≤ d (v i) := by
    obtain ⟨j,hj,rfl⟩ := hall a
    exact ho _ _ (hi.le.trans ((he j hj).mp ha)) hj
  simpa [mul_comm] using sum_le_sum hl

end SpectrumTest
end OpenQuantumProblem15
