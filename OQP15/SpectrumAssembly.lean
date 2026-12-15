module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.SpectrumOrder
public import OQP15.SpectrumBlocks

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace SpectrumTest

open Finset
variable {n m r p : ℕ}

theorem assemble (hm : n ≤ m) (hp : 3 ≤ p) (hpn : p ≤ n)
    (hq : Q p ≤ r) (htail : r+Q (p+1) ≤ n*m)
    (hs : ∀ x : ℕ → ℝ, Good r x → Tests r p x →
      (r:ℝ)*(∑ i ∈ range r, x i^2) ≤ (m:ℝ)^2) :
    Design.budget n m r := by
  intro T hd ha U hu
  let d := fun i => (T i i).re
  have hc : Fintype.card (Id n m) = n*m := by simp [Id]
  have hr : r < n*m := by
    have hh := Q_mono (show 4 ≤ p+1 by omega)
    rw [show Q 4 = 6 by rfl] at hh
    omega
  have hr0 : 0 < r := by
    have hh := (Q_mono hp).trans hq
    exact lt_of_lt_of_le (by decide : 0 < Q 3) hh
  obtain ⟨v,hv,ho,hall⟩ := sorted d hc (by omega)
  let H := (range r).image v
  let S := Hᶜ
  let t := (∑ j ∈ S, d j) / (S.card:ℝ)
  have he := tail v hv hc hr
  have hS : S.card = n*m-r := he.1
  have hH : H.card = r := by
    have hh : Set.InjOn v ↑(range r) := fun _ hi _ hj =>
      hv ((mem_range.mp hi).trans hr) ((mem_range.mp hj).trans hr)
    unfold H
    rw [card_image_of_injOn hh,card_range]
  have hpos : (0:ℝ) < S.card := by
    exact_mod_cast (show 0 < S.card by rw [hS]; omega)
  have ht : t * S.card = ∑ j ∈ S, d j := div_mul_cancel₀ _ hpos.ne'
  have ht' : 0 ≤ t := div_nonneg (sum_nonneg fun i _ =>
    (Complex.nonneg_iff.mp (hd.1.diag_nonneg (i:=i))).1) hpos.le
  have hd1 : ∑ i, d i = 1 := by
    simpa [Matrix.trace,Complex.re_sum,d] using congrArg Complex.re hd.2
  have ht0 : 0 < t := by
    by_contra! hz
    have h2 := cut hm (by omega : 2 ≤ n) ((Q_mono (by omega : 2 ≤ p)).trans hq)
      v (hv.mono (Set.Iio_subset_Iio (le_trans (Nat.add_le_add_left (Q_mono (show 3 ≤ p+1 by omega)) r) htail)))
      T ha S (fun i hi => he.2 i (hi.trans_le ((Nat.add_le_add_left (Q_mono (show 3 ≤ p+1 by omega)) r).trans htail))) (fun _ => 1)
    have h3 : d (v 0) ≤ 3*t := by
      norm_num [Fin.sum_univ_succ,Q] at h2
      unfold d t
      linarith only [h2]
    have h4 : ∑ i, d i ≤ 0 := by
      apply sum_nonpos
      intro i _
      obtain ⟨j,hj,rfl⟩ := hall i
      exact (ho _ j (Nat.zero_le j) hj).trans (by linarith only [h3,hz])
    linarith only [hd1,h4]
  let x (i : ℕ) := d (v i)/t - 1
  have hl (i : ℕ) (hi : i < r) : 0 ≤ x i :=
    sub_nonneg.mpr ((le_div_iff₀ ht0).mpr (by
      rw [one_mul]
      exact bound_tail v d hv ho hall hc hr i hi))
  have hg : Good r x := ⟨hl,fun i j hij hj =>
    sub_le_sub (div_le_div_of_nonneg_right (ho i j hij (hj.trans hr)) ht') le_rfl⟩
  have htest : Tests r p x := tests hm hpn hq htail v hv T ha S he.2 rfl ht0
  let y (a : Id n m) := max (d a/t-1) 0
  have hy (i) (hi : i < r) : y (v i) = x i := max_eq_left (hl i hi)
  have hy0 (a) : 0 ≤ y a := le_max_right _ _
  have ym {a b} (hh : d a ≤ d b) : y a ≤ y b :=
    max_le_max (sub_le_sub (div_le_div_of_nonneg_right hh ht') le_rfl) le_rfl
  have hu' : U.card = H.card := hu.trans hH.symm
  have hhi (a) (ha' : a ∈ H) : y (v r) ≤ y a := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha'
    exact ym (ho i r (mem_range.mp hi).le hr)
  have hlow (a) (ha' : a ∉ H) : y a ≤ y (v r) := by
    obtain ⟨j,hj,rfl⟩ := hall a
    exact ym (ho r j ((he.2 j hj).mp (mem_compl.mpr ha')) hj)
  refine ⟨t,y,ht',?_,?_,?_⟩
  · intro i _
    change d i ≤ _
    rw [mul_comm,← div_le_iff₀ ht0]
    linarith only [show d i/t-1 ≤ y i from le_max_left _ _]
  · have hb := head_max U H hu' (fun a => y a^2) (y (v r)^2)
      (fun a ha' => pow_le_pow_left₀ (hy0 _) (hhi a ha') 2)
      (fun a ha' => pow_le_pow_left₀ (hy0 _) (hlow a ha') 2)
    apply le_trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg r))
    have ee : ∑ i ∈ H, y i ^ 2 = ∑ i ∈ range r, x i ^ 2 := by
      rw [sum_image_head v hv hr.le (fun a => y a^2)]
      exact sum_congr rfl fun i hi => by rw [hy i (mem_range.mp hi)]
    rw [ee]
    exact hs x hg htest
  · have hb := head_max U H hu' y (y (v r)) hhi hlow
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hb) ht')
    have heq : t*(∑ i ∈ H, y i) = (∑ i ∈ H, d i) - H.card*t := by
      rw [mul_sum]
      have hsum : ∑ i ∈ H, t*y i = ∑ i ∈ H, (d i - t) := by
        refine sum_congr rfl fun a ha' => ?_
        obtain ⟨i,hi,rfl⟩ := mem_image.mp ha'
        rw [hy i (mem_range.mp hi)]
        unfold x
        field_simp
      rw [hsum,sum_sub_distrib,sum_const,nsmul_eq_mul]
    have htrace : (∑ i ∈ H, d i) + (∑ i ∈ S, d i) = 1 :=
      (sum_add_sum_compl H d).trans hd1
    have hc' : (H.card:ℝ) + S.card = (n:ℝ)*m := by
      exact_mod_cast (show H.card + S.card = n*m by rw [hH,hS]; omega)
    rw [mul_add,heq,← hc']
    linarith only [ht,htrace]

end SpectrumTest
end OpenQuantumProblem15
