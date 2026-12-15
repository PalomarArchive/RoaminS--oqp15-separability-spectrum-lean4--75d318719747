module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.SchmidtSplit
public import OQP15.SchmidtRadical

@[expose] public section

/- OQP15.SchmidtPay -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Schmidt
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra
variable {n m : ℕ} {R H : State n m} {v : Vec n m}

variable {e : Fin n ↪ Fin m} {s : Fin n → ℝ} {x y : Vec n m} {d : ℝ} {i j k l : Fin n}

theorem pay_identity (h : Boundary R (diagV e s)) (hh : H.IsHermitian) (i j) :
    pay H R e s i j + pay H R e s j i =
    weight R e i j / (s i*s j) * edgeCost H e s i j := by
  rw [pay,pay,weight_symm h j i]
  by_cases hz : s i*s j = 0
  · rw [weight_zero h hz]
    simp
  have hi := left_ne_zero_of_mul hz
  have hj := right_ne_zero_of_mul hz
  rw [edgeCost,Q_pair_pair,coeff_symm hh e j i]
  unfold coeff axis
  field_simp
  ring

theorem basic_nn (h : Boundary R (diagV e s)) (hp : Valid H e s) (i j) :
    0 ≤ basic H R e s i j := by
  refine mul_nonneg (lower_pos h i j).le (add_nonneg (hp.off_nonneg i j) ?_)
  split
  · exact hp.rest i
  exact le_rfl

theorem pay_nn (h : Boundary R (diagV e s)) (hs : ∀ i, 0 ≤ s i)
    (hh : H.IsHermitian) (hp : Valid H e s) (i j) :
    0 ≤ pay H R e s i j + pay H R e s j i := by
  rw [pay_identity h hh]
  by_cases hn : i=j
  · rw [hn,weight_self,zero_div,zero_mul]
  exact mul_nonneg (div_nonneg (weight_nonneg h hs i j) (mul_nonneg (hs i) (hs j)))
    (hp.edge hs hn)

noncomputable def fee (H R : State n m) (e : Fin n ↪ Fin m) (s : Row n) (i j : Fin n) :=
  basic H R e s i j + (pay H R e s i j + pay H R e s j i)/2

theorem fee_sum (h : Boundary R (diagV e s)) (H : State n m) :
    (H*partialTranspose R).trace.re = (P e*partialTranspose H*P e*R).trace.re +
      ∑ i, ∑ j, fee H R e s i j := by
  have he := pt_trace_pair H (partialTranspose R)
  rw [pt_invol] at he
  rw [← he,cut_trace h,Complex.add_re,Complex.re_sum]
  congr 1
  simp only [Complex.re_sum,row_split h,fee,Finset.sum_add_distrib,← Finset.sum_div]
  rw [Finset.sum_comm (f:=fun i j => pay H R e s j i)]
  ring

end Schmidt

end OpenQuantumProblem15

end

/- OQP15.SchmidtZero -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Schmidt
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra
variable {n m : ℕ} {R H : State n m} {v : Vec n m}

variable {e : Fin n ↪ Fin m} {s : Fin n → ℝ} {x y : Vec n m} {d : ℝ} {i j k l : Fin n}

theorem vanish (hn : 2 ≤ n) (hm : 2 ≤ m)
    (h : Boundary R (diagV e s)) (hs : ∀ i, 0 ≤ s i)
    (hh : H.IsHermitian) (hp : Valid H e s)
    (ht : (H*partialTranspose R).trace.re ≤ 0) :
    (P e*H).trace.re ≤ 0 ∧ (∀ i j, off H e i j = 0) ∧
    (∀ i, restD H e s i = 0) ∧ (∀ i j, 0 < weight R e i j →
      0 < s i → 0 < s j → edgeCost H e s i j = 0) := by
  obtain ⟨hl,ε,hε,he⟩ := rectangle hn hm h hs hh hp
  have ha (i j) := basic_nn h hp i j
  have hb (i j) := pay_nn h hs hh hp i j
  have hf (i j) : 0 ≤ fee H R e s i j :=
    add_nonneg (ha i j) (div_nonneg (hb i j) (by norm_num))
  have hg (i) := Finset.sum_nonneg (s:=Finset.univ) fun j _ => hf i j
  have hw := Finset.sum_nonneg (s:=Finset.univ) fun i _ => hg i
  rw [fee_sum h] at ht
  have hz : (∑ i, ∑ j, fee H R e s i j) ≤ 0 := by linarith [mul_nonneg hε.le hl]
  have hc (i j) := each_zero (hf i) (each_zero hg hz i).le j
  have hd (i j) : off H e i j + (if i=j then restD H e s i else 0) = 0 := by
    have hu := hc i j
    rw [fee] at hu
    have hv : basic H R e s i j = 0 := by linarith [ha i j,hb i j]
    exact (mul_eq_zero.mp hv).resolve_left (lower_pos h i j).ne'
  refine ⟨nonpos_of_mul_nonpos_right (by linarith : ε*(P e*H).trace.re ≤ 0) hε,?_,?_,?_⟩
  · intro i j
    by_cases hij : i=j
    · simp [off,hij]
    simpa [hij] using hd i j
  · intro i
    simpa [off] using hd i i
  intro i j hi hj hk
  have hu := hc i j
  rw [fee] at hu
  have hv : pay H R e s i j + pay H R e s j i = 0 := by linarith [ha i j,hb i j]
  rw [pay_identity h hh] at hv
  exact (mul_eq_zero.mp hv).resolve_left (div_pos hi (mul_pos hj hk)).ne'

end Schmidt

end OpenQuantumProblem15

end

/- OQP15.SchmidtSpokes -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Schmidt
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra
variable {n m : ℕ} {R H : State n m} {v : Vec n m}

variable {e : Fin n ↪ Fin m} {s : Fin n → ℝ} {x y : Vec n m} {d : ℝ} {i j k l : Fin n}

theorem supported_columns (h : Boundary R (diagV e s)) (hs : ∀ i, 0 ≤ s i)
    (hh : H.IsHermitian) (hk : H *ᵥ diagV e s = 0) (hp : Valid H e s)
    (ho : ∀ i j, off H e i j = 0)
    (hz : ∀ i j, 0 < weight R e i j → 0 < s i → 0 < s j → edgeCost H e s i j = 0)
    (l i) (hi : 0 < s i) : coeff H e l i = 0 := by
  obtain ⟨k,hm,hw⟩ := peak h hs
  have hc (j) (hj : 0 < s j) : s k * coeff H e l j = s j * coeff H e l k := by
    by_cases hjk : j=k
    · rw [hjk]
    have he := hz j k (hw j hj hjk) hj hm
    rw [edgeCost,ho,ho,add_zero,mul_zero,add_zero] at he
    have hu := Q_radical (coeff_symm hh e) (coeff_positive h hh hk hp ho) he (Pi.single l 1)
    rw [Q_single_pair] at hu
    linarith
  have ht : 0 < ∑ j, s j*s j :=
    Finset.sum_pos' (fun j _ => mul_self_nonneg (s j))
      ⟨k,Finset.mem_univ _,mul_self_pos.mpr hm.ne'⟩
  have hv : (∑ j, s j*s j)*coeff H e l k = s k*(∑ j, s j*coeff H e l j) := by
    rw [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rcases (hs j).eq_or_lt with hj|hj
    · rw [← hj,zero_mul,zero_mul,zero_mul,mul_zero]
    rw [mul_assoc,← hc j hj,mul_left_comm]
  rw [coeff_kernel hk,mul_zero] at hv
  have he := hc i hi
  rw [(mul_eq_zero.mp hv).resolve_left ht.ne',mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_left hm.ne'

theorem exclude_diag (hn : 2 ≤ n) (hm : 2 ≤ m)
    (h : Boundary R (diagV e s)) (hs : ∀ i, 0 ≤ s i) : False := by
  obtain ⟨H,hh,hk,ht,hg,hp⟩ := h.restricted hn hm
  obtain ⟨hl,ho,hr,hz⟩ := vanish hn hm h hs hh hp hg
  have ha (i j) : axis H e i j = 0 := by
    by_cases hij : i=j
    · subst j
      rcases (hs i).eq_or_lt with hi|hi
      · simpa only [restD,ite_eq_left hi.symm] using hr i
      exact supported_columns h hs hh hk hp ho hz i i hi
    simpa [off,hij] using ho i j
  rw [trace_split e H,Complex.add_re,Complex.re_sum] at ht
  have he (i j) : (H (i,e j) (i,e j)).re = 0 := ha i j
  simp only [Complex.re_sum,he,Finset.sum_const_zero,add_zero] at ht
  exact ht.not_ge hl

theorem ordered_exclusion (hn : 2 ≤ n) (hle : n ≤ m) (h : Boundary R v) : False := by
  let e : Fin n ↪ Fin m := ⟨fun i => i.castLE hle,fun i j he => Fin.ext (congrArg (@Fin.val m) he)⟩
  obtain ⟨T,t,ht,hb⟩ := normal_form e hn (hn.trans hle) h
  exact exclude_diag hn (hn.trans hle) hb ht

end Schmidt

end OpenQuantumProblem15

end
