module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.BoundaryReduction

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Schmidt
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra
variable {n m : ℕ} {R H : State n m} {v : Vec n m}

theorem rev_mul (H R : State n m) : rev (H*R) = rev H * rev R := by
  ext i j : 2
  exact ((Equiv.prodComm _ _).sum_comp (fun k => H i.swap k * R k j.swap)).symm

theorem rev_trace (R : State n m) : (rev R).trace = R.trace :=
  (Equiv.prodComm _ _).sum_comp (fun k => R k k)

theorem rev_det (R : State n m) : (rev R).det = R.det :=
  Matrix.det_submatrix_equiv_self (Equiv.prodComm _ _) R

theorem rev_unit (hu : R ∈ unitaryGroup _ ℂ) : rev R ∈ unitaryGroup _ ℂ := by
  rw [mem_unitaryGroup_iff]
  change rev R * rev (star R) = 1
  rw [← rev_mul,mem_unitaryGroup_iff.mp hu]
  ext ⟨i,j⟩ ⟨k,l⟩ : 2
  simp [rev,Matrix.one_apply,and_comm]

theorem rev_den (hr : IsDensityMatrix R) : IsDensityMatrix (rev R) :=
  ⟨hr.1.submatrix Prod.swap,(rev_trace R).trans hr.2⟩

theorem rev_ppt (hr : IsPPT R) : IsPPT (rev R) :=
  (hr.submatrix Prod.swap).transpose

theorem rev_appt (ha : IsAbsolutelyPPT R) : IsAbsolutelyPPT (rev R) := by
  intro U hu
  have hh := rev_ppt (ha _ (rev_unit hu))
  rw [rev_mul,rev_mul] at hh
  exact hh

theorem rev_closure (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hp : R ∈ closure (pptBad n m)) : rev R ∈ closure (pptBad m n) := by
  have hc : Continuous (rev : State n m → State m n) :=
    continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply _).comp (continuous_apply _)
  refine (show closure (pptBad n m) ⊆ rev ⁻¹' closure (pptBad m n) from ?_) hp
  refine closure_minimal ?_ (isClosed_closure.preimage hc)
  rintro X ⟨hx,ht,he⟩
  apply subset_closure
  refine ⟨rev_den hx,rev_ppt ht,fun hs => ?_⟩
  obtain ⟨W,hw,_,hg⟩ := separate (by omega : 0 < n) (by omega : 0 < m) hx he
  have hh := no_detection (rev_bp hw) hs
  rw [← rev_mul,rev_trace] at hh
  exact hg.not_ge hh

end Schmidt

end OpenQuantumProblem15
