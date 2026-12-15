module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.SchmidtColumns

@[expose] public section

/- OQP15.SchmidtGraph -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Schmidt
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra
variable {n m : ℕ} {R H : State n m} {v : Vec n m}

variable {e : Fin n ↪ Fin m} {s : Fin n → ℝ} {x y : Vec n m} {d : ℝ} {i j k l : Fin n}

theorem pt_diag (h : Boundary R (diagV e s)) (t : Fin n → ℝ) (i) :
    (partialTranspose R *ᵥ diagV e t) (i,e i) =
    ((lower R e i i * t i - ∑ j, weight R e i j * t j : ℝ):ℂ) := by
  have he (j) : partialTranspose R (i,e i) (j,e j) =
      (if j=i then (lower R e i i:ℂ) else 0) - (weight R e i j:ℂ) := by
    change R (i,e j) (j,e i) = _
    rw [entry_R h,weight_symm h j i]
    by_cases hj : j=i
    · simp [hj,weight_self]
    simp [hj,(Ne.symm hj)]
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,diagV,mul_ite,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,he,sub_mul,Finset.sum_sub_distrib,
    ite_mul,zero_mul,Finset.sum_ite_eq',Complex.ofReal_sub,Complex.ofReal_sum,
    Complex.ofReal_mul]

theorem equilibrium (h : Boundary R (diagV e s)) (i) :
    lower R e i i * s i = ∑ j, weight R e i j * s j := by
  have hh := pt_diag h s i
  rw [h.2.2.2.2.2.2.1,Pi.zero_apply] at hh
  exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hh.symm)

theorem spoke (h : Boundary R (diagV e s)) (hs : ∀ i, 0 ≤ s i)
    (hi : 0 < s i) (hk : ∀ j, s j ≤ s k) (hne : i ≠ k) : 0 < weight R e i k := by
  have ht := mul_pos (lower_pos h i i) hi
  rw [equilibrium h] at ht
  by_contra! hz
  apply ht.not_ge
  apply Finset.sum_nonpos
  intro j _
  by_cases hj : i=j
  · rw [← hj,weight_self,zero_mul]
  exact mul_nonpos_of_nonpos_of_nonneg
    ((weight_mono h hj hne (mul_le_mul_of_nonneg_left (hk j) hi.le)).trans hz) (hs j)

theorem peak (h : Boundary R (diagV e s)) (hs : ∀ i, 0 ≤ s i) :
    ∃ k, 0 < s k ∧ ∀ i, 0 < s i → i ≠ k → 0 < weight R e i k := by
  obtain ⟨i,hi⟩ := supported h
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ s ⟨i,Finset.mem_univ _⟩
  have hh (j) := hk j (Finset.mem_univ _)
  exact ⟨k,lt_of_lt_of_le ((hs i).lt_of_ne (Ne.symm hi)) (hh i),
    fun _ hj hne => spoke h hs hj hh hne⟩

end Schmidt

end OpenQuantumProblem15

end

/- OQP15.SchmidtLimits -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Schmidt
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra
variable {n m : ℕ} {R H : State n m} {v : Vec n m}

variable {e : Fin n ↪ Fin m} {s : Fin n → ℝ} {x y : Vec n m} {d : ℝ} {i j k l : Fin n}

structure Interval (R : State n m) (e : Fin n ↪ Fin m) (a b : ℝ) : Prop where
  pos : 0 < b
  low : ∀ i j, lower R e i j ≤ b
  high : ∀ i j, i ≠ j → a ≤ upper R e i j
  out : ∀ x : Vec n m, (∀ i j, x (i,e j) = 0) → star x ⬝ᵥ x = 1 →
    b ≤ (form R x).re ∧ (form R x).re ≤ a
  order : b ≤ a

theorem exterior_eigen (s : Fin n → ℝ) (hx : ∀ i j, x (i,e j) = 0) :
    Eigen (flipOp e s) 0 x := by
  unfold Eigen
  rw [Complex.ofReal_zero,zero_smul]
  funext ⟨i,b⟩
  by_cases hb : b ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hb
    rw [inside,hx,mul_zero,Pi.zero_apply]
  exact outside s x i hb

theorem interval (hn : 2 ≤ n) (h : Boundary R (diagV e s)) (hs : ∀ i, 0 ≤ s i) :
    ∃ a b, Interval R e a b := by
  let i₀ : Fin n := ⟨0,by omega⟩
  let i₁ : Fin n := ⟨1,by omega⟩
  let S := Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)
  have hn' : S.Nonempty := ⟨(i₀,i₁),Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,fun h => by have := congrArg Fin.val h; simp [i₀,i₁] at this⟩⟩
  obtain ⟨⟨i,j⟩,_,hl⟩ := Finset.exists_max_image Finset.univ
    (fun p : Fin n × Fin n => lower R e p.1 p.2) ⟨(i₀,i₁),Finset.mem_univ _⟩
  obtain ⟨⟨k,l⟩,hm,hu⟩ := Finset.exists_min_image S
    (fun p => upper R e p.1 p.2) hn'
  have hnkl : k ≠ l := (Finset.mem_filter.mp hm).2
  obtain ⟨z,hz,hz',he⟩ := lower_data R e s i j
  have ht : upper R e k l = (form R (minusV e k l)).re := ite_eq_right hnkl
  have hp := mul_nonneg (hs i) (hs j)
  have hq := neg_nonpos.mpr (mul_nonneg (hs k) (hs l))
  refine ⟨_,_,lower_pos h i j,fun r t => hl (r,t) (Finset.mem_univ _),
    fun r t hrt => hu (r,t) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hrt⟩),?_,?_⟩
  · intro w hw hw'
    rw [he,ht]
    refine ⟨ordered h (flat_plus h i j) hz (exterior_eigen s hw) hz' hw' hp,?_⟩
    rcases hq.eq_or_lt with he'|hlt
    · have hf := flat_minus h k l
      have hy := minus_eigen e s k l
      rw [he'] at hf hy
      exact (flat_weight h hf (exterior_eigen s hw) hy hw' (signed_frame e hnkl).ri).le
    exact reverse_order h.2.2.1 h.2.2.2.2.2.2.1 (exterior_eigen s hw)
      (minus_eigen e s k l) (distinct_frame (pt_hermitian (proj_hermitian _))
        (exterior_eigen s hw) (minus_eigen e s k l) hlt.ne' hw' (signed_frame e hnkl).ri) hlt
  rw [he,ht]
  exact ordered h (flat_plus h i j) hz (minus_eigen e s k l) hz'
    (signed_frame e hnkl).ri (hq.trans hp)

end Schmidt

end OpenQuantumProblem15

end

/- OQP15.SchmidtBalance -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Schmidt
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra
variable {n m : ℕ} {R H : State n m} {v : Vec n m}

variable {e : Fin n ↪ Fin m} {s : Fin n → ℝ} {x y : Vec n m} {d : ℝ} {i j k l : Fin n}

theorem ones (h : Boundary R (diagV e s)) :
    0 ≤ ∑ i, (lower R e i i - ∑ j, weight R e i j) := by
  have ht : IsPPT R := by simpa using h.2.2.1 1 (Submonoid.one_mem _)
  have he := (Complex.nonneg_iff.mp
    (ht.dotProduct_mulVec_nonneg (diagV e 1))).1
  simp only [dotProduct,Fintype.sum_prod_type,Pi.star_apply] at he
  have hh (i : Fin n) : ∑ b : Fin m, star (diagV e 1 (i,b)) *
      (partialTranspose R *ᵥ diagV e 1) (i,b) =
      ((lower R e i i - ∑ j, weight R e i j : ℝ):ℂ) := by
    rw [Finset.sum_eq_single (e i)]
    · rw [pt_diag h]
      simp [diagV]
    · intro b _ hb
      simp [diagV,(Ne.symm hb)]
    · simp
  simpa only [hh,Complex.re_sum,Complex.ofReal_re] using he

variable {a b : ℝ}

noncomputable def slack (R : State n m) (e : Fin n ↪ Fin m) (a b : ℝ) (i j : Fin n) :=
  if i=j then b - lower R e i i else weight R e i j - (a-b)/2

theorem slack_nn (q : Interval R e a b) (i j) : 0 ≤ slack R e a b i j := by
  unfold slack
  split
  · exact sub_nonneg.mpr (q.low _ _)
  · rename_i hn
    rw [weight]
    linarith [q.low i j,q.high i j hn]

theorem slack_sum (h : Boundary R (diagV e s)) (a b : ℝ) :
    (∑ i, ∑ j, slack R e a b i j) ≤ (n:ℝ)*(b - ((n:ℝ)-1)*((a-b)/2)) := by
  have he (i j) : slack R e a b i j = weight R e i j - (a-b)/2 +
      (if j=i then b - lower R e i i + (a-b)/2 else 0) := by
    by_cases hn : i=j
    · subst j
      simp [slack,weight_self]
    simp [slack,hn,(Ne.symm hn)]
  have hs (i) : ∑ j, slack R e a b i j =
      (b - ((n:ℝ)-1)*((a-b)/2)) - (lower R e i i - ∑ j, weight R e i j) := by
    simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true]
    ring
  simp only [hs,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have hh := ones h
  rw [Finset.sum_sub_distrib] at hh
  linarith

end Schmidt

end OpenQuantumProblem15

end

/- OQP15.SchmidtEquality -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Schmidt
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra
variable {n m : ℕ} {R H : State n m} {v : Vec n m}

variable {e : Fin n ↪ Fin m} {s : Fin n → ℝ} {x y : Vec n m} {d : ℝ} {i j k l : Fin n}

theorem each_zero {α : Type} [Fintype α] {f : α → ℝ} (hp : ∀ i, 0 ≤ f i)
    (ht : ∑ i, f i ≤ 0) (i) : f i = 0 :=
  le_antisymm ((Finset.single_le_sum (f:=f) (fun j _ => hp j) (Finset.mem_univ i)).trans ht)
    (hp i)

variable {a b : ℝ}

theorem saturated (hn : 2 ≤ n) (h : Boundary R (diagV e s))
    (q : Interval R e a b) (ht : ((n:ℝ)+1)*b ≤ ((n:ℝ)-1)*a) :
    (∀ i j, lower R e i j = b) ∧ (∀ i j, i ≠ j → upper R e i j = a) ∧
    ((n:ℝ)-1)*a = ((n:ℝ)+1)*b := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hh := slack_sum h a b
  have hp (i) := Finset.sum_nonneg (s:=Finset.univ) (fun j _ => slack_nn q i j)
  have he : b - ((n:ℝ)-1)*((a-b)/2) = 0 := by
    refine le_antisymm (by linarith) ?_
    exact nonneg_of_mul_nonneg_right
      ((Finset.sum_nonneg fun i _ => hp i).trans hh) (by linarith)
  rw [he,mul_zero] at hh
  have hz (i j) := each_zero (slack_nn q i) (each_zero hp hh i).le j
  refine ⟨?_,?_,by linarith⟩
  · intro i j
    have hc := hz i j
    by_cases hij : i=j
    · subst j
      rw [slack,ite_eq_left rfl] at hc
      exact (sub_eq_zero.mp hc).symm
    rw [slack,ite_eq_right hij,weight] at hc
    linarith [q.low i j,q.high i j hij]
  · intro i j hij
    have hc := hz i j
    rw [slack,ite_eq_right hij,weight] at hc
    linarith [q.low i j,q.high i j hij]

end Schmidt

end OpenQuantumProblem15

end
