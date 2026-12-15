module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.VerbatimDefs

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

theorem uniform_fibre {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] (s : Set (X × Y)) (x : X)
    (h : ∀ y, (x,y) ∈ interior s) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∀ z ∈ V, ∀ y, (z,y) ∈ s := by
  let F := Prod.fst '' (interior s)ᶜ
  have hc : IsClosed F := isClosedMap_fst_of_compactSpace _ isOpen_interior.isClosed_compl
  refine ⟨Fᶜ,hc.isOpen_compl,?_,?_⟩
  · rintro ⟨⟨a,b⟩,hab,he⟩
    change a = x at he
    subst a
    exact hab (h b)
  · intro z hz y
    apply interior_subset
    by_contra hn
    exact hz ⟨(z,y),hn,rfl⟩

theorem uniform_orbit {X K : Type} [TopologicalSpace X] [TopologicalSpace K]
    [CompactSpace K] {N M : Type} [Fintype N] [Fintype M]
    [DecidableEq N] [DecidableEq M]
    (R : X → Matrix (N × M) (N × M) ℂ)
    (U : K → Matrix (N × M) (N × M) ℂ)
    (hu : ∀ k, U k ∈ Matrix.unitaryGroup (N × M) ℂ)
    (full : ∀ A ∈ Matrix.unitaryGroup (N × M) ℂ, ∃ k, U k = A)
    (x : X)
    (h : ∀ k, (x,k) ∈ interior {p : X × K |
      IsPPT (U p.2 * R p.1 * star (U p.2)) →
      IsSeparable (U p.2 * R p.1 * star (U p.2))}) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∀ z ∈ V,
      IsAbsolutelyPPT (R z) → IsAbsolutelySeparable (R z) := by
  obtain ⟨V,hV,hx,hf⟩ := uniform_fibre _ x h
  refine ⟨V,hV,hx,?_⟩
  intro z hz hp A hA
  obtain ⟨k,rfl⟩ := full A hA
  exact hf z hz k (hp (U k) (hu k))

end OpenQuantumProblem15
