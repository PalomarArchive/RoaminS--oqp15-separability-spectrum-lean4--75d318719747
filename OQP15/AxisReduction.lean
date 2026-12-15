module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.ProductAxis
public import OQP15.ProductPosition

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Maximal
open PurityContact Compress
variable {n m : ℕ}

theorem only_product (hn : 2 ≤ n) (hm : 2 ≤ m)
    {R W : State n m} (hp : (R,W) ∈ closure (bad n m))
    (hw : W = 1 - ((n:ℝ)*m-1) • R) (he : (W*W).trace.re = 1) :
    ∃ a b, star (Pair.prod a b) ⬝ᵥ Pair.prod a b = 1 ∧
      W = vecMulVec (Pair.prod a b) (star (Pair.prod a b)) := by
  have hx (v : Vec n m) (hu : star v ⬝ᵥ v = 1)
      (hW : W = vecMulVec v (star v) ∨ partialTranspose W = vecMulVec v (star v))
      (H) (hs : FaceSupport v H) :
      ∃ a b, star (Pair.prod a b) ⬝ᵥ Pair.prod a b = 1 ∧
        W = vecMulVec (Pair.prod a b) (star (Pair.prod a b)) := by
    by_cases hv : EntangledVector v
    · exact False.elim <| face_impossible hs hv hu
    obtain ⟨a,b,rfl⟩ := product_of_minors hu hv
    rcases hW with hW|hW
    · exact ⟨a,b,hu,hW⟩
    have hh : W = vecMulVec (Pair.prod a (star b)) (star (Pair.prod a (star b))) := by
      have hg : W = partialTranspose (partialTranspose W) := rfl
      rw [hg,hW]
      ext ⟨i,j⟩ ⟨k,l⟩ : 2
      simp only [partialTranspose,vecMulVec_apply,Pair.prod,Pi.star_apply,star_mul,star_star]
      ring
    have ht := full_trace (limits hp).2.2.1.1 (limits hp).2.2.2.1
    change W.trace = 1 at ht
    exact ⟨a,star b,by rwa [dotProduct_comm,← trace_vecMulVec,← hh],hh⟩
  have ht : 0 ≤ (n:ℝ)*m-1 := by
    have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
    have hm' : 2 ≤ (m:ℝ) := by exact_mod_cast hm
    nlinarith
  obtain ⟨v,hv,hs⟩ := contact_form hp hw he
  rcases hs with hs|hs
  · have hW : W = vecMulVec v (star v) := by rw [hw,hs,sub_sub_cancel]
    have hsub : bad n m ⊆ detected n m := by
      intro p h
      exact ⟨h.1,h.2.2⟩
    have hd : (R,W) ∈ closure (detected n m) := closure_mono hsub hp
    rw [hW] at hd
    obtain ⟨H,h⟩ := face_support hd hv ht hs
    exact hx v hv (Or.inl hW) H h
  · have hW : partialTranspose W = vecMulVec v (star v) := by
      rw [hw,pt_one_sub,hs,sub_sub_cancel]
    have hd := pt_detected hp
    rw [hW] at hd
    obtain ⟨H,h⟩ := face_support hd hv ht hs
    exact hx v hv (Or.inr hW) H h


theorem at_axis (hn : 2 ≤ n) (hm : 2 ≤ m)
    {i : Fin n} {j : Fin m} {R W : State n m}
    (hp : (R,W) ∈ closure (positioned i j))
    (hb : (R*R).trace.re ≤ 1 / ((n:ℝ)*m-1)) :
    W = axisProjector i j ∧ W = 1 - ((n:ℝ)*m-1) • R := by
  have ht : (R,W) ∈ closure (bad n m) := closure_mono Set.inter_subset_left hp
  have hk : Peaked W i j :=
    closure_minimal Set.inter_subset_right ((closed_peak i j).preimage continuous_snd) hp
  obtain ⟨hw,he,_⟩ := saturate hn hm ht hb
  obtain ⟨a,b,hu,ha⟩ := only_product hn hm ht hw he
  obtain ⟨x,y,hx,hy,hv⟩ := rank_test hu
  refine ⟨ha.trans (only_axis hu ?_),hw⟩
  have hh := hk x y hx hy
  rwa [ha,hv,Complex.one_re] at hh



theorem beyond_of_axis (hn : 2 ≤ n) (hm : 2 ≤ m)
    (i : Fin n) (j : Fin m)
    (hex : ∀ R : State n m, (R,axisProjector i j) ∈ closure (positioned i j) →
      axisProjector i j = 1 - ((n:ℝ)*m-1) • R → False) :
    ∃ η : ℝ, 0 < η ∧ ∀ R : State n m, IsDensityMatrix R → IsAbsolutelyPPT R →
      (R*R).trace.re ≤ 1 / ((n:ℝ)*m-1)+η → IsAbsolutelySeparable R := by
  let f (p : State n m × State n m) := (p.1*p.1).trace.re
  have hc : Continuous f :=
    Complex.continuous_re.comp (cont_trace.comp (continuous_fst.mul continuous_fst))
  let t := 1 / ((n:ℝ)*m-1)
  have hc' : IsCompact (closure (positioned i j)) :=
    compact_bad.of_isClosed_subset isClosed_closure (closure_mono Set.inter_subset_left)
  have he : ∃ η : ℝ, 0 < η ∧ ∀ p ∈ positioned i j, t+η < f p := by
    by_cases h : (positioned i j).Nonempty
    · obtain ⟨⟨R,W⟩,hp,hmin⟩ := hc'.exists_isMinOn
        (h.mono subset_closure) hc.continuousOn
      have hh : t < f (R,W) := by
        by_contra! hle
        obtain ⟨he,hs⟩ := at_axis hn hm hp hle
        subst W
        exact hex R hp hs
      refine ⟨(f (R,W)-t)/2,by linarith,fun q hq => ?_⟩
      exact lt_of_lt_of_le (by linarith : t+(f (R,W)-t)/2 < f (R,W))
        (hmin (subset_closure hq))
    · exact ⟨1,one_pos,fun p hp => (h ⟨p,hp⟩).elim⟩
  obtain ⟨η,hη,hb⟩ := he
  refine ⟨η,hη,fun R hr ha h U hu => ?_⟩
  by_contra hns
  have hr' := Bridge.isDensityMatrix_conj hr hu
  obtain ⟨W,hw,ht,hneg⟩ := separate (by omega : 0 < n) (by omega : 0 < m) hr' hns
  obtain ⟨p,hp,hq⟩ := position_bad i j (R:=U * R * star U) (W:=W) ⟨hr',rotation ha hu,hw,ht,hneg⟩
  have hh := hb p hp
  simp only [f,hq,Bridge.trace_conj_mul_conj hu] at hh
  exact hh.not_ge h

end Maximal
end OpenQuantumProblem15
