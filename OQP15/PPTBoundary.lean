module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.GapDensity
public import OQP15.KondraLimit

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace PurityContact
open _root_.OpenQuantumProblem15.Maximal
variable {n m : ℕ}

theorem pt_detection {R W : State n m} (hr : IsDensityMatrix R) (hp : IsPPT R)
    (hw : IsProductPositive W) (ht : W.trace.re = 1) (hg : (W*R).trace.re < 0) :
    (partialTranspose R,partialTranspose W) ∈ detected n m := by
  refine ⟨⟨hp,hr.2⟩,⟨pt_hermitian hw.1,fun a b => ?_⟩,ht,?_⟩
  · change 0 ≤ (Compress.L (partialTranspose W) a b a b).re
    rw [Compress.transpose_L]
    exact hw.2 _ _
  · change (partialTranspose W * partialTranspose R).trace.re < 0
    rwa [pt_trace_pair]

theorem ppt_witness (hn : 2 ≤ n) (hm : 2 ≤ m)
    {R : State n m} (hr : R ∈ closure (pptBad n m)) :
    ∃ W : State n m, IsProductPositive W ∧ W.trace.re = 1 ∧ (W*R).trace.re ≤ 0 ∧
      (R,W) ∈ closure (detected n m) ∧
      (partialTranspose R,partialTranspose W) ∈ closure (detected n m) := by
  let f (p : State n m × State n m) := (partialTranspose p.1,partialTranspose p.2)
  have hc : Continuous f :=
    (cont_pt.comp continuous_fst).prodMk (cont_pt.comp continuous_snd)
  let T := {p : State n m × State n m | IsProductPositive p.2 ∧ p.2.trace.re = 1 ∧
    (p.2*p.1).trace.re ≤ 0 ∧ p ∈ closure (detected n m) ∧ f p ∈ closure (detected n m)}
  have ht : IsClosed T :=
    (closed_bp.preimage continuous_snd).inter
      ((isClosed_eq (Complex.continuous_re.comp (cont_trace.comp continuous_snd))
        continuous_const).inter ((isClosed_le (Complex.continuous_re.comp
          (cont_trace.comp (continuous_snd.mul continuous_fst))) continuous_const).inter
        (isClosed_closure.inter (isClosed_closure.preimage hc))))
  let S := (box n m ×ˢ box n m) ∩ T
  have hs : IsCompact S := (compact_box.prod compact_box).inter_right ht
  have hsub : closure (pptBad n m) ⊆ Prod.fst '' S := by
    refine closure_minimal ?_ (hs.image continuous_fst).isClosed
    rintro A ⟨ha,hp,he⟩
    obtain ⟨W,hw,ht',hg⟩ := separate (by omega : 0 < n) (by omega : 0 < m) ha he
    exact ⟨(A,W),⟨⟨density_box ha,bp_box hw ht'⟩,hw,ht',hg.le,
      subset_closure (show (A,W) ∈ detected n m from ⟨ha,hw,ht',hg⟩),
      subset_closure (pt_detection ha hp hw ht' hg)⟩,rfl⟩
  obtain ⟨⟨A,W⟩,⟨_,h⟩,he⟩ := hsub hr
  change A = R at he
  subst A
  exact ⟨W,h⟩

theorem face_kernel {v : Vec n m} (hu : star v ⬝ᵥ v = 1)
    {R : State n m} {t : ℝ} (ht : 0 < t)
    (he : t • R = 1 - vecMulVec v (star v)) : R *ᵥ v = 0 := by
  have hz : t • (R *ᵥ v) = 0 := by
    rw [← smul_mulVec,he,sub_mulVec,one_mulVec,dyad_vec,hu,one_smul,sub_self]
  exact (smul_eq_zero.mp hz).resolve_left ht.ne'

theorem ppt_purity (hn : 2 ≤ n) (hm : 2 ≤ m)
    {R : State n m} (hp : R ∈ closure (pptBad n m)) (hr : IsDensityMatrix R)
    (hd : R.det ≠ 0) : 1 / ((n:ℝ)*m-1) < (R*R).trace.re := by
  by_contra! hle
  obtain ⟨W,hw,ht,hg,_,hz⟩ := ppt_witness hn hm hp
  obtain ⟨he,hq,_,_⟩ := saturate_pair hn hm hr hw ht hg hle
  have hpos : 0 < (n:ℝ)*m-1 := by
    have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
    have hm' : 2 ≤ (m:ℝ) := by exact_mod_cast hm
    nlinarith
  obtain ⟨v,hv,hs|hs⟩ := contact_form_pair hw ht he hq
  · have hne : v ≠ 0 := by intro h; simp [h] at hv
    exact hd (exists_mulVec_eq_zero_iff.mp ⟨v,hne,face_kernel hv hpos hs⟩)
  · have hW : partialTranspose W = vecMulVec v (star v) := by
      rw [he,pt_one_sub,hs,sub_sub_cancel]
    rw [hW] at hz
    obtain ⟨H,h⟩ := face_support hz hv hpos.le hs
    exact Compress.face_impossible h (kernel_entangled hr hd hv (face_kernel hv hpos hs)) hv

end PurityContact

end OpenQuantumProblem15
