module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.ContactCommutation
public import OQP15.KondraSquare
public import OQP15.KondraClosed

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace PurityContact
open _root_.OpenQuantumProblem15.Maximal OrbitVariation
variable {n m : ℕ}

def Boundary (R : State n m) (v : Vec n m) : Prop :=
  R ∈ closure (pptBad n m) ∧ IsDensityMatrix R ∧ IsAbsolutelyPPT R ∧ R.det ≠ 0 ∧
  star v ⬝ᵥ v = 1 ∧ EntangledVector v ∧ partialTranspose R *ᵥ v = 0 ∧
  partialTranspose (proj v)*R = R*partialTranspose (proj v)

theorem boundary_of_zero {R : State n m} (hp : R ∈ closure (pptBad n m))
    (hr : IsDensityMatrix R) (ha : IsAbsolutelyPPT R) (hd : R.det ≠ 0)
    (hz : (partialTranspose R).det = 0) : ∃ v, Boundary R v := by
  obtain ⟨v,hv,hk⟩ := exists_mulVec_eq_zero_iff.mpr hz
  obtain ⟨c,hc⟩ := normalize hv
  have he : partialTranspose R *ᵥ (c • v) = 0 := by rw [Matrix.mulVec_smul,hk,smul_zero]
  exact ⟨_,hp,hr,ha,hd,hc,kernel_entangled hr hd hc he,he,kernel_commutes hr ha he⟩

theorem bad_ppt {R W : State n m} (hp : (R,W) ∈ closure (bad n m)) :
    R ∈ closure (pptBad n m) := by
  refine (show closure (bad n m) ⊆ Prod.fst ⁻¹' closure (pptBad n m) from ?_) hp
  refine closure_minimal ?_ (isClosed_closure.preimage continuous_fst)
  rintro ⟨A,B⟩ ⟨hr,ha,hw,_,hg⟩
  apply subset_closure
  exact ⟨hr,by simpa using ha 1 (Submonoid.one_mem _),
    fun hs => hg.not_ge (no_detection hw hs)⟩

theorem gap_boundary (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hx : ∀ (R : State n m) v, Boundary R v → False) : gap n m := by
  apply gap_of_limits hn hm
  intro R W hp
  have hd := bad_invertible hn hm hp
  refine ⟨hd,fun hz => ?_⟩
  have hh := limits hp
  obtain ⟨v,hv⟩ := boundary_of_zero (bad_ppt hp) hh.1 hh.2.1 hd hz
  exact hx _ v hv

theorem ratio_boundary (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hx : ∀ (R : State n m) v, Boundary R v → False)
    (he : ∀ R : State n m, R ∈ closure (pptBad n m) → IsDensityMatrix R →
      Kondra.Test R (((n:ℝ)+1)/(n-1)) → (partialTranspose R).det = 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ R : State n m, IsDensityMatrix R → IsPPT R →
      (∃ a b : ℝ, 0 < b ∧ a/b ≤ ((n:ℝ)+1)/(n-1)+η ∧ ∀ v : Vec n m, star v ⬝ᵥ v = 1 →
        b ≤ (star v ⬝ᵥ R.mulVec v).re ∧ (star v ⬝ᵥ R.mulVec v).re ≤ a) → IsSeparable R := by
  apply ratio_gain
  intro R hp hr _ ht
  have ha := (Kondra.absolute_ratio hn (by omega : 0 < m) hr ht).appt
  have hd := (Kondra.purity_bound hr (t:=((n:ℝ)+1)/(n-1)) ht).1
  obtain ⟨v,hv⟩ := boundary_of_zero hp hr ha hd (he R hp hr ht)
  exact hx _ v hv

end PurityContact

end OpenQuantumProblem15
