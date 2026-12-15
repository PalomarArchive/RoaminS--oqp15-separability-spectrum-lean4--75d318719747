module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.SpectrumPrefix

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace SpectrumTest

open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {D r : ℕ}

omit [DecidableEq ι] in
theorem sorted (d : ι → ℝ) (hc : Fintype.card ι = D) (hD : 0 < D) :
    ∃ (v : ℕ → ι), Set.InjOn v (Set.Iio D) ∧
      (∀ i j, i ≤ j → j < D → d (v j) ≤ d (v i)) ∧ (∀ a, ∃ i < D, v i = a) := by
  let e := (Fintype.equivFinOfCardEq hc).symm
  let u := fun i => -d (e i)
  let f := (Tuple.sort u).trans e
  let v (i : ℕ) := f (if hi : i < D then ⟨i,hi⟩ else ⟨0,hD⟩)
  have he (i : ℕ) (hi : i < D) : v i = f ⟨i,hi⟩ := by simp [v,hi]
  refine ⟨v,?_,?_,?_⟩
  · intro i hi j hj hh
    rw [he i hi,he j hj] at hh
    exact congrArg Fin.val (f.injective hh)
  · intro i j hij hj
    rw [he _ (hij.trans_lt hj),he _ hj]
    exact neg_le_neg_iff.mp (Tuple.monotone_sort u (show
      (⟨i,hij.trans_lt hj⟩ : Fin D) ≤ ⟨j,hj⟩ from hij))
  · intro a
    exact ⟨(f.symm a).val,(f.symm a).isLt,(he _ (f.symm a).isLt).trans (f.apply_symm_apply a)⟩

omit [Fintype ι] in
theorem sum_image_head (v : ℕ → ι) (hv : Set.InjOn v (Set.Iio D))
    (hr : r ≤ D) (d : ι → ℝ) :
    ∑ a ∈ (range r).image v, d a = ∑ i ∈ range r, d (v i) :=
  sum_image (fun _ hi _ hj => hv ((mem_range.mp hi).trans_le hr) ((mem_range.mp hj).trans_le hr))

theorem tail (v : ℕ → ι) (hv : Set.InjOn v (Set.Iio D))
    (hc : Fintype.card ι = D) (hr : r < D) :
    let S := ((range r).image v)ᶜ
    S.card = D-r ∧ ∀ i < D, v i ∈ S ↔ r ≤ i := by
  have hh : Set.InjOn v ↑(range r) := fun _ hi _ hj =>
    hv ((mem_range.mp hi).trans hr) ((mem_range.mp hj).trans hr)
  dsimp only
  rw [card_compl,card_image_of_injOn hh,card_range,hc]
  refine ⟨rfl,fun i hi => ?_⟩
  rw [mem_compl,mem_image]
  constructor
  · intro h
    exact le_of_not_gt fun h' => h ⟨i,mem_range.mpr h',rfl⟩
  · rintro h ⟨j,hj,he⟩
    rw [mem_range] at hj
    exact (h.not_gt (hv (hj.trans hr) hi he ▸ hj))

end SpectrumTest
end OpenQuantumProblem15
