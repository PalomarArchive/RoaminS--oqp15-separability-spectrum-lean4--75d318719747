module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.PhaseMajor

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace RankThree
open PurityContact Finset
variable {n m r : ℕ}

theorem spectral_data {K R : State n m} (hk : K.PosSemidef)
    (hr : IsDensityMatrix R) (ha : IsAbsolutelyPPT R)
    (hrank : Module.finrank ℂ (LinearMap.range K.mulVecLin) ≤ r)
    (hrd : r ≤ n*m) :
    ∃ (T : State n m) (S : Finset (Fin n × Fin m)) (k : Fin n × Fin m → ℝ),
      IsDensityMatrix T ∧ IsAbsolutelyPPT T ∧ S.card = r ∧ (∀ i, 0 ≤ k i) ∧
      K.trace.re = ∑ i ∈ S, k i ∧ (K*K).trace.re = ∑ i ∈ S, k i^2 ∧
      (K*R).trace.re = ∑ i ∈ S, k i*(T i i).re ∧
      ∃ V : State n m, Vᴴ * V = 1 ∧ K = V * diagonal (fun i => (k i:ℂ)) * star V := by
  classical
  obtain ⟨U,k,hU,he⟩ := GurvitsBarnum.Contr.exists_cdiag_of_isHermitian hk.isHermitian
  let D := diagonal (fun i => (k i : ℂ))
  have hu : U ∈ Matrix.unitaryGroup _ ℂ := mem_unitaryGroup_iff'.mpr hU
  have hv : star U ∈ Matrix.unitaryGroup _ ℂ := by
    rw [mem_unitaryGroup_iff,star_star]
    exact hU
  change K = U * D * star U at he
  have he' : star U * K * U = D := by
    rw [he,← Matrix.mul_assoc,← Matrix.mul_assoc,(mem_unitaryGroup_iff'.mp hu),Matrix.one_mul,
      Matrix.mul_assoc,mem_unitaryGroup_iff'.mp hu,Matrix.mul_one]
  have hD : D.PosSemidef := by
    rw [← he']
    exact hk.conjTranspose_mul_mul_same U
  have hp (i) : 0 ≤ k i := by
    simpa [D] using (Complex.nonneg_iff.mp (hD.diag_nonneg (i:=i))).1
  have hd : D.rank ≤ r := by
    rw [← he']
    exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hrank)
  let A := Finset.univ.filter fun i => (k i : ℂ) ≠ 0
  have hA : A.card ≤ r := by
    unfold D at hd
    rw [rank_diagonal] at hd
    simpa only [A,Fintype.card_subtype] using hd
  obtain ⟨S,hS,_,hs⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ A) hA
    (by simpa using hrd)
  have hz (i) (hi : i ∉ S) : k i = 0 := by
    by_contra hn
    exact hi (hS (by simp [A,hn]))
  let T := star U * R * star (star U)
  refine ⟨T,S,k,Bridge.isDensityMatrix_conj hr hv,rotation ha hv,hs,hp,?_,?_,?_,⟨U,hU,he⟩⟩
  · rw [he,trace_mul_cycle,mem_unitaryGroup_iff'.mp hu,Matrix.one_mul]
    simp only [D,trace_diagonal,Complex.re_sum,Complex.ofReal_re]
    exact (Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => hz i hi)).symm
  · rw [he,Bridge.trace_conj_mul_conj hu]
    unfold D
    rw [diagonal_mul_diagonal,trace_diagonal]
    simp [Complex.re_sum,← pow_two,← Complex.ofReal_pow]
    exact (Finset.sum_subset (Finset.subset_univ S)
      (fun i _ hi => by rw [hz i hi]; norm_num)).symm
  · have ee : (K*R).trace = (D*T).trace := by
      rw [he,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm]
      simp only [T,star_star,Matrix.mul_assoc]
    rw [ee]
    simp [D,Matrix.trace,Complex.re_sum,diagonal_mul]
    exact (Finset.sum_subset (Finset.subset_univ S)
      (fun i _ hi => by rw [hz i hi,zero_mul])).symm

theorem order_set {S : Finset J} (hs : S.card = 3) (d : J → ℝ) :
    ∃ f : I → J, Function.Injective f ∧ Antitone (d ∘ f) ∧
      ∀ g : J → ℝ, ∑ i ∈ S, g i = ∑ i, g (f i) := by
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥S = 3 by simpa using hs)).symm
  let y (i : I) := -d (e i).val
  let b := (Tuple.sort y).trans e
  refine ⟨fun i => (b i).val,Subtype.val_injective.comp b.injective,?_,?_⟩
  · intro i j h
    exact neg_le_neg_iff.mp (Tuple.monotone_sort y h)
  intro g
  rw [Finset.sum_subtype S (fun _ => Iff.rfl) g]
  exact (b.sum_comp (fun i : ↥S => g i.val)).symm

end RankThree
end OpenQuantumProblem15
