module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.PurityBeyond
public import OQP15.CompressRotate
public import OQP15.Filter

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace PurityContact

variable {n m : ℕ}

theorem bp_products {W : State n m} (hw : IsProductPositive W) :
    Contact.PositiveProducts W := by
  intro A B ha hb
  obtain ⟨r,x,rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp ha
  obtain ⟨s,y,rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hb
  have he : (∑ i, vecMulVec (x i) (star (x i))) ⊗ₖ
      (∑ j, vecMulVec (y j) (star (y j))) =
      ∑ i, ∑ j, GurvitsBarnum.prodRankOne (x i) (y j) := by
    ext a b : 2
    simp only [Matrix.sum_apply,GurvitsBarnum.prodRankOne,kroneckerMap_apply,
      Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [he]
  simp only [Matrix.mul_sum,trace_sum,Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    (GurvitsBarnum.isBlockPositive_iff_trace W).mp hw.2 (x i) (y j)

theorem no_detection {R W : State n m} (hw : IsProductPositive W)
    (hs : IsSeparable R) : 0 ≤ (W * R).trace.re := by
  simpa using Contact.filtered (bp_products hw) hs 1 1

theorem bad_purity (hn : 2 ≤ n) (hm : 2 ≤ m)
    {R W : State n m} (hp : (R,W) ∈ closure (bad n m)) :
    1 / ((n:ℝ)*m-1) < (R*R).trace.re := by
  obtain ⟨η,hη,hb⟩ := purity_beyond_gurvits_barnum n m hn hm
  let t := 1 / ((n:ℝ)*m-1)
  have hc : Continuous (fun p : State n m × State n m => (p.1*p.1).trace.re) :=
    Complex.continuous_re.comp (cont_trace.comp (continuous_fst.mul continuous_fst))
  have hs : closure (bad n m) ⊆ {p | t+η ≤ (p.1*p.1).trace.re} := by
    refine closure_minimal ?_ (isClosed_le continuous_const hc)
    rintro ⟨X,Y⟩ ⟨hx,ha,hy,_,hne⟩
    change t+η ≤ (X*X).trace.re
    by_contra! h
    have hsep : IsSeparable X := by
      simpa using hb X hx ha h.le 1 (Submonoid.one_mem _)
    exact hne.not_ge (no_detection hy hsep)
  exact lt_of_lt_of_le (lt_add_of_pos_right t hη) (hs hp)

theorem bad_invertible (hn : 2 ≤ n) (hm : 2 ≤ m)
    {R W : State n m} (hp : (R,W) ∈ closure (bad n m)) : R.det ≠ 0 := by
  intro hs
  have hh := limits hp
  exact (bad_purity hn hm hp).not_ge (SpectrumTest.flat_purity hn hm (R:=R) hh.1 hh.2.1 hs).le

theorem density_gap (hn : 2 ≤ n) (hm : 2 ≤ m) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ R : State n m, IsDensityMatrix R → IsAbsolutelyPPT R →
      ¬ IsSeparable R → ∀ v : Vec n m, star v ⬝ᵥ v = 1 → ε ≤ (star v ⬝ᵥ R.mulVec v).re := by
  let S := closure (bad n m) ×ˢ {v : Vec n m | star v ⬝ᵥ v = 1}
  have hc : IsCompact S := compact_bad.prod compact_units
  let f (p : (State n m × State n m) × Vec n m) := (star p.2 ⬝ᵥ p.1.1.mulVec p.2).re
  have hf : Continuous f := cont_pair.comp (continuous_fst.fst.prodMk continuous_snd)
  have hb : ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ S, ε ≤ f p := by
    by_cases h : S.Nonempty
    · obtain ⟨⟨⟨R,W⟩,v⟩,⟨hp,hv⟩,hmin⟩ := hc.exists_isMinOn h hf.continuousOn
      exact ⟨_,positive (limits hp).1.1 (bad_invertible hn hm hp) hv,fun _ hq => hmin hq⟩
    · exact ⟨1,one_pos,fun p hp => (h ⟨p,hp⟩).elim⟩
  obtain ⟨ε,hε,h⟩ := hb
  refine ⟨ε,hε,fun R hr ha he v hv => ?_⟩
  obtain ⟨W,hw,ht,hneg⟩ := separate (by omega : 0 < n) (by omega : 0 < m) hr he
  exact h ((R,W),v) ⟨subset_closure (show (R,W) ∈ bad n m from ⟨hr,ha,hw,ht,hneg⟩),hv⟩

theorem kernel_entangled {R : State n m} (hr : IsDensityMatrix R) (hd : R.det ≠ 0)
    {v : Vec n m} (hu : star v ⬝ᵥ v = 1) (hz : partialTranspose R *ᵥ v = 0) :
    EntangledVector v := by
  by_contra h
  obtain ⟨a,b,rfl⟩ := Compress.product_of_minors hu h
  exact hd (prod_kernel hr (by intro h0; simp [h0] at hu) hz)

end PurityContact

end OpenQuantumProblem15
