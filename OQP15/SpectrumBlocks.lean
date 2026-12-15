module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.SpectrumPrefix

@[expose] public section

/- OQP15.SpectrumSmall -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace SpectrumTest

open Finset
variable {r p : ℕ} {x : ℕ → ℝ}

def Good (r : ℕ) (x : ℕ → ℝ) : Prop :=
  (∀ i < r, 0 ≤ x i) ∧ (∀ i j, i ≤ j → j < r → x j ≤ x i)

set_option maxHeartbeats 600000 in
theorem six (hr : 6 ≤ r) (hp : 4 ≤ p) (h : Tests r p x) (g : Good r x) :
    ∑ i ∈ range 6, x i^2 ≤ 4 := by
  have ht := h 4 hp (Equiv.swap 2 3) (by
    intro i hi
    exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))
  have hs := Bounds.six_test (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
    (g.1 _ (by omega)) (g.2 _ _ (by decide) (by omega)) (g.2 _ _ (by decide) (by omega))
    (g.2 _ _ (by decide) (by omega)) (g.2 _ _ (by decide) (by omega))
    (g.2 _ _ (by decide) (by omega)) (by
      intro a b c d
      have hh := ht ![a,b,c,d]
      norm_num [Fin.sum_univ_succ,Q,show (Equiv.swap 2 3 : Equiv.Perm ℕ) 0 = 0 by decide,
      show (Equiv.swap 2 3 : Equiv.Perm ℕ) 1 = 1 by decide,
      show (Equiv.swap 2 3 : Equiv.Perm ℕ) 2 = 3 by decide,
      show (Equiv.swap 2 3 : Equiv.Perm ℕ) 3 = 2 by decide,
      show (Equiv.swap 2 3 : Equiv.Perm ℕ) 4 = 4 by decide,
      show (Equiv.swap 2 3 : Equiv.Perm ℕ) 5 = 5 by decide] at hh
      linarith only [hh])
  simpa [sum_range_succ] using hs.1

def tenOrder : Equiv.Perm ℕ :=
  (Equiv.swap 2 4) * (Equiv.swap 4 5) * (Equiv.swap 5 7) * (Equiv.swap 7 6) * (Equiv.swap 6 3)

set_option maxHeartbeats 1500000 in
theorem star_test (hr : 10 ≤ r) (hp : 5 ≤ p) (h : Tests r p x) :
    x 0^2+x 1^2+x 2^2+x 3^2+
      (x 4*x 0*x 1+x 5*x 0*x 2+x 6*x 0*x 3+
      x 7*x 1*x 2+x 8*x 1*x 3+x 9*x 2*x 3) ≤ 4 := by
  have ht := h 5 hp tenOrder (by
    intro i hi
    unfold tenOrder
    simp only [Equiv.Perm.mul_apply]
    simp only [ite_false,Equiv.swap_apply_def,show i ≠ 2 by omega,show i ≠ 3 by omega,show i ≠ 4 by omega,show i ≠ 5 by omega,show i ≠ 6 by omega,show i ≠ 7 by omega]) ![2,x 0,x 1,x 2,x 3]
  norm_num [Fin.sum_univ_succ,Q,show (tenOrder : Equiv.Perm ℕ) 0 = 0 by decide,
      show (tenOrder : Equiv.Perm ℕ) 1 = 1 by decide,
      show (tenOrder : Equiv.Perm ℕ) 2 = 4 by decide,
      show (tenOrder : Equiv.Perm ℕ) 3 = 2 by decide,
      show (tenOrder : Equiv.Perm ℕ) 4 = 5 by decide,
      show (tenOrder : Equiv.Perm ℕ) 5 = 7 by decide,
      show (tenOrder : Equiv.Perm ℕ) 6 = 3 by decide,
      show (tenOrder : Equiv.Perm ℕ) 7 = 6 by decide,
      show (tenOrder : Equiv.Perm ℕ) 8 = 8 by decide,
      show (tenOrder : Equiv.Perm ℕ) 9 = 9 by decide] at ht
  linarith only [ht]

end SpectrumTest
end OpenQuantumProblem15

end

/- OQP15.SpectrumTen -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace SpectrumTest

open Finset
variable {r p : ℕ} {x : ℕ → ℝ}

set_option maxHeartbeats 2000000 in
theorem ten (hr : 10 ≤ r) (hp : 5 ≤ p) (h : Tests r p x) (g : Good r x) :
    ∑ i ∈ range 10, x i^2 ≤ 4 := by
  have a0 := g.1 0 (by omega)
  have a1 := g.1 1 (by omega)
  have a2 := g.1 2 (by omega)
  have a3 := g.1 3 (by omega)
  have a4 := g.1 4 (by omega)
  have a5 := g.1 5 (by omega)
  have a6 := g.1 6 (by omega)
  have a7 := g.1 7 (by omega)
  have a8 := g.1 8 (by omega)
  have a9 := g.1 9 (by omega)
  have b0 := g.2 0 1 (by decide) (by omega)
  have b1 := g.2 1 2 (by decide) (by omega)
  have b2 := g.2 2 3 (by decide) (by omega)
  have b3 := g.2 3 4 (by decide) (by omega)
  have b4 := g.2 4 5 (by decide) (by omega)
  have b5 := g.2 5 6 (by decide) (by omega)
  have b6 := g.2 6 7 (by decide) (by omega)
  have b7 := g.2 7 8 (by decide) (by omega)
  have b8 := g.2 8 9 (by decide) (by omega)
  simp only [sum_range_succ,sum_range_zero]
  rcases le_total 6 (3*x 0 + 2*x 1 + x 2) with H|H
  · have ht := star_test hr hp h
    have c0 := mul_le_mul_of_nonneg_left (g.2 1 4 (by decide) (by omega))
      (mul_nonneg a4 a0)
    have c1 := mul_le_mul_of_nonneg_left (g.2 2 5 (by decide) (by omega))
      (mul_nonneg a5 a0)
    have c2 := mul_le_mul_of_nonneg_left (g.2 3 6 (by decide) (by omega))
      (mul_nonneg a6 a0)
    have c3 := mul_le_mul_of_nonneg_left (g.2 2 7 (by decide) (by omega))
      (mul_nonneg a7 a1)
    have c4 := mul_le_mul_of_nonneg_left (g.2 3 8 (by decide) (by omega))
      (mul_nonneg a8 a1)
    have c5 := mul_le_mul_of_nonneg_left (g.2 3 9 (by decide) (by omega))
      (mul_nonneg a9 a2)
    have d0 := mul_nonneg (show 0 ≤ 3*x 0 - 2*x 1 - x 2 by linarith only [b0,b1])
      (show 0 ≤ x 4^2 - x 5^2 by nlinarith only [a5,b4])
    have d1 := mul_nonneg (show 0 ≤ 6*x 0 - 4*x 1 - 2*x 2 by linarith only [b0,b1])
      (show 0 ≤ x 5^2 - x 6^2 by nlinarith only [a6,b5])
    have d2 := mul_nonneg (show 0 ≤ 9*x 0 - 6*x 1 - 3*x 2 by linarith only [b0,b1])
      (show 0 ≤ x 6^2 - x 7^2 by nlinarith only [a7,b6])
    have d3 := mul_nonneg (show 0 ≤ 6*x 0 - 2*x 1 - 4*x 2 by linarith only [b0,b1])
      (show 0 ≤ x 7^2 - x 8^2 by nlinarith only [a8,b7])
    have d4 := mul_nonneg (show 0 ≤ 3*x 0 + 2*x 1 - 5*x 2 by linarith only [b0,b1])
      (show 0 ≤ x 8^2 - x 9^2 by nlinarith only [a9,b8])
    have hh := mul_nonneg (sub_nonneg.mpr H)
      (show 0 ≤ x 4^2+x 5^2+x 6^2+x 7^2+x 8^2+x 9^2 by positivity)
    linarith only [ht,c0,c1,c2,c3,c4,c5,d0,d1,d2,d3,d4,hh]
  · have hf := prefix_le h (show 2 ≤ p by omega)
    have hg := prefix_le h (show 3 ≤ p by omega)
    have hh := prefix_le h (show 4 ≤ p by omega)
    have hj := prefix_le h hp
    norm_num [Q,sum_range_succ] at hf hg hh hj
    have hc := Bounds.ten_cut (x 0) (x 1) (x 2) (x 3) (x 6)
      (by linarith) (by linarith) (by linarith) (by linarith) a6
      (by linarith) (by linarith) (by linarith) (by linarith)
    have hl := mul_le_mul_of_nonneg_left hh (show 0 ≤ x 3-x 6 by linarith)
    have hm := mul_le_mul_of_nonneg_left hj a6
    have f4 := mul_le_mul_of_nonneg_left (g.2 3 4 (by decide) (by omega)) a4
    have f5 := mul_le_mul_of_nonneg_left (g.2 3 5 (by decide) (by omega)) a5
    have f7 := mul_le_mul_of_nonneg_left (g.2 6 7 (by decide) (by omega)) a7
    have f8 := mul_le_mul_of_nonneg_left (g.2 6 8 (by decide) (by omega)) a8
    have f9 := mul_le_mul_of_nonneg_left (g.2 6 9 (by decide) (by omega)) a9
    linarith only [hc,hl,hm,f4,f5,f7,f8,f9]

end SpectrumTest
end OpenQuantumProblem15

end

/- OQP15.SpectrumBlocks -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace SpectrumTest

open Finset
variable {r p : ℕ} {x : ℕ → ℝ}

theorem count (k : ℕ) (hk : 1 ≤ k) :
    (Q k : ℝ) = (k:ℝ)*(k-1)/2 := by
  have he : 2*Q k = k*(k-1) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Q_succ,Nat.add_sub_cancel]
      by_cases h : k=0
      · subst k; rfl
      have h' := ih (by omega)
      have hh : k*(k-1)+k=k*k := by rw [Nat.mul_sub, Nat.mul_one,Nat.sub_add_cancel (by nlinarith)]
      nlinarith
  have h' : (2:ℝ)*Q k = (k:ℝ)*((k-1:ℕ):ℝ) := by exact_mod_cast he
  rw [Nat.cast_sub hk,Nat.cast_one] at h'
  linarith

theorem block (g : Good r x) (h : Tests r p x) (hr : Q p ≤ r) {k : ℕ}
    (hk : 5 ≤ k) (hle : k+1 ≤ p) :
    ∑ i ∈ range k, x (Q k+i)^2 ≤ (4:ℝ)/k := by
  have hq := (Q_mono hle).trans hr
  rw [Q_succ] at hq
  have ht := g.1 (Q k) (by omega)
  have hc : 4 ≤ (k:ℝ) := by exact_mod_cast (show 4 ≤ k by omega)
  have hb (i : ℕ) (hi : i ∈ range k) : 0 ≤ x (Q k+i) ∧ x (Q k+i) ≤ x (Q k) := by
    rw [mem_range] at hi
    exact ⟨g.1 _ (by omega),g.2 _ _ (by omega) (by omega)⟩
  rw [le_div_iff₀ (by linarith : 0 < (k:ℝ)),mul_comm]
  apply Bounds.next_block _ _ _ hc ht
  · have hh := sum_le_sum (s:=range k) fun i hi => pow_le_pow_left₀ (hb i hi).1 (hb i hi).2 2
    simpa using hh
  have hw := prefix_le h hle
  rw [Q_succ,sum_range_add,Nat.cast_add,Nat.cast_one] at hw
  have hh := sum_le_sum (s:=range (Q k)) (fun i hi =>
    g.2 i (Q k) (le_of_lt (mem_range.mp hi)) (by omega))
  rw [sum_const,card_range,nsmul_eq_mul,count k (by omega)] at hh
  have he := sum_le_sum (s:=range k) fun i hi =>
    mul_le_mul_of_nonneg_right (hb i hi).2 (hb i hi).1
  simp only [← pow_two,← mul_sum] at he
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ ht
  linarith

theorem blocks (hr : Q p ≤ r) (h : Tests r p x) (g : Good r x)
    {k : ℕ} (hk : 5 ≤ k) (hkp : k ≤ p) :
    ∑ i ∈ range (Q k), x i^2 ≤ 4 + ∑ j ∈ Ico 5 k, (4:ℝ)/j := by
  induction k, hk using Nat.le_induction with
  | base =>
    have he := (Q_mono hkp).trans hr
    rw [Ico_self,sum_empty,add_zero]
    exact ten he hkp h g
  | succ k hk ih =>
    rw [Q_succ,sum_range_add,sum_Ico_succ_top hk,← add_assoc]
    exact add_le_add (ih (by omega)) (block g h hr hk hkp)

theorem score (hp : 4 ≤ p) (hr : Q p ≤ r) (h : Tests r p x) (g : Good r x) :
    ∑ i ∈ range r, x i^2 ≤
      4 + (∑ j ∈ Ico 5 p, (4:ℝ)/j) + 4*((r-Q p:ℕ):ℝ)/((p-1:ℕ):ℝ)^2 := by
  have hh : ∑ i ∈ range (Q p), x i^2 ≤ 4 + (∑ j ∈ Ico 5 p, (4:ℝ)/j) := by
    rcases hp.eq_or_lt with he|he
    · subst p
      rw [Ico_eq_empty_of_le (by decide : 4 ≤ 5),sum_empty,add_zero]
      exact six hr le_rfl h g
    · exact blocks hr h g he le_rfl
  have he : ∑ i ∈ range r, x i^2 = (∑ i ∈ range (Q p), x i^2) +
      (∑ i ∈ range (r-Q p), x (Q p+i)^2) := by
    simpa only [Nat.add_sub_of_le hr] using sum_range_add (fun i => x i^2) (Q p) (r-Q p)
  rw [he]
  apply add_le_add hh
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have h1 : 0 < ((p-1:ℕ):ℝ) := by exact_mod_cast (show 0 < p-1 by omega)
  have hB (i : ℕ) (hi : i ∈ range (r-Q p)) : x (Q p+i)^2 ≤ (2/((p-1:ℕ):ℝ))^2 := by
    rw [mem_range] at hi
    have hu := sum_le_sum (s:=range (Q p)) fun j hj =>
      g.2 j (Q p+i) (by rw [mem_range] at hj; omega) (by omega)
    rw [sum_const,card_range,nsmul_eq_mul,count p (by omega)] at hu
    apply pow_le_pow_left₀ (g.1 _ (by omega)) _ 2
    rw [le_div_iff₀ h1,Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]
    apply le_of_mul_le_mul_left _ hp0
    linarith only [hu.trans (prefix_le h le_rfl)]
  refine (sum_le_sum hB).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,div_pow]
  exact le_of_eq (by ring)

end SpectrumTest
end OpenQuantumProblem15

end
