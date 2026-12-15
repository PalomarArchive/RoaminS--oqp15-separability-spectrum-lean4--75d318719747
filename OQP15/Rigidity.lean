module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.RigidityInitial

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.Rigid


set_option maxHeartbeats 6000000 in
theorem last {H : Mat} (p : IsProductPositive H) (pat : Pattern H) :
    H (1,1) (2,2) = 0 ∧ H (2,2) (1,1) = 0 ∧
    H (1,2) (2,1) = H (2,2) (2,2) ∧ H (2,1) (1,2) = H (2,2) (2,2) := by
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21,g22,g23,g24,g25,g26,g27,g28,g29,g30,g31,g32,g33,g34,g35,g36,g37,g38,g39,g40,g41,g42,g43,g45,g46,g47,g48,g49,g50,g51,g53,g54,g55,g56,g57,g58,g59,g60,g61,g62,g63,g64,g65,g66,g67,g69,g70,g71,g72,g73,g74,g75,g77,g78,g79⟩ := pat
  have eq14 : Q H a14 b14 + Q H ![2,1,1] ![1,1,1] = 0 := by
    norm_num [Q,L,Pair.prod,a14,b14,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      *,Complex.star_def,Complex.mul_re,Complex.mul_im]
    ring
  have f14 : ContactZero H a14 b14 :=
    at_zero p (le_antisymm (by linarith only [eq14,show 0 ≤ Q H ![2,1,1] ![1,1,1] from p.2 _ _]) (p.2 _ _))
  have e14_1 := (f14 ![0,1,0]).1.1
  norm_num [L,Pair.prod,a14,b14,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
    *] at e14_1
  have r14_1 := congrArg Complex.re e14_1
  have m14_1 := congrArg Complex.im e14_1
  norm_num [Complex.star_def,Complex.mul_re,Complex.mul_im] at r14_1 m14_1
  have e14_2 := (f14 ![0,0,1]).1.1
  norm_num [L,Pair.prod,a14,b14,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
    *] at e14_2
  have r14_2 := congrArg Complex.re e14_2
  have m14_2 := congrArg Complex.im e14_2
  norm_num [Complex.star_def,Complex.mul_re,Complex.mul_im] at r14_2 m14_2
  have eq16 : Q H a16 b16 + Q H ![2,1,Complex.I] ![1,1,Complex.I] = 0 := by
    norm_num [Q,L,Pair.prod,a16,b16,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      *,Complex.star_def,Complex.mul_re,Complex.mul_im]
    ring
  have f16 : ContactZero H a16 b16 :=
    at_zero p (le_antisymm (by linarith only [eq16,show 0 ≤ Q H ![2,1,Complex.I] ![1,1,Complex.I] from p.2 _ _]) (p.2 _ _))
  have e16_1 := (f16 ![0,1,0]).1.1
  norm_num [L,Pair.prod,a16,b16,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
    *] at e16_1
  have r16_1 := congrArg Complex.re e16_1
  have m16_1 := congrArg Complex.im e16_1
  norm_num [Complex.star_def,Complex.mul_re,Complex.mul_im] at r16_1 m16_1
  have e16_2 := (f16 ![0,0,1]).1.1
  norm_num [L,Pair.prod,a16,b16,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
    *] at e16_2
  have r16_2 := congrArg Complex.re e16_2
  have m16_2 := congrArg Complex.im e16_2
  norm_num [Complex.star_def,Complex.mul_re,Complex.mul_im] at r16_2 m16_2
  refine ⟨?_,?_,?_,?_⟩
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [r14_1,m14_1,r16_1,m16_1]
    · rw [Complex.zero_im]
      linarith only [r14_1,m14_1,r16_1,m16_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [r14_2,m14_2,r16_2,m16_2]
    · rw [Complex.zero_im]
      linarith only [r14_2,m14_2,r16_2,m16_2]
  · apply Complex.ext
    · linarith only [r14_1,m14_1,r16_1,m16_1]
    · linarith only [r14_1,m14_1,r16_1,m16_1]
  · apply Complex.ext
    · linarith only [r14_2,m14_2,r16_2,m16_2]
    · linarith only [r14_2,m14_2,r16_2,m16_2]

set_option maxHeartbeats 7000000 in
theorem finish (W : Mat) (htr : W.trace = 1) (s : ℝ) (hs : s = (Real.sqrt 2)⁻¹)
    (pat : Pattern (scaled s W)) (hp : IsProductPositive (scaled s W)) :
    W = canonicalSupportingWitness := by
  have h2 : (s:ℂ)^2 = 1/2 := by
    have hr : s^2=1/2 := by rw [hs,inv_pow,Real.sq_sqrt (by norm_num),one_div]
    rw [← Complex.ofReal_pow,hr]
    norm_num
  have hsi : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (s:ℂ) := by rw [hs,Complex.ofReal_inv]
  have hn : (s:ℂ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by rw [hs]; positivity)
  have dn (i : Ix) : d s i ≠ 0 := by unfold d; split <;> simp [hn]
  obtain ⟨g44,g76,g52,g68⟩ := last hp pat
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21,g22,g23,g24,g25,g26,g27,g28,g29,g30,g31,g32,g33,g34,g35,g36,g37,g38,g39,g40,g41,g42,g43,g45,g46,g47,g48,g49,g50,g51,g53,g54,g55,g56,g57,g58,g59,g60,g61,g62,g63,g64,g65,g66,g67,g69,g70,g71,g72,g73,g74,g75,g77,g78,g79⟩ := pat
  have ht : W (2,2) (2,2) = 1/4 := by
    norm_num [Matrix.trace,Fintype.sum_prod_type,Fin.sum_univ_succ] at htr
    norm_num [scaled,d,hn] at g0 g10 g20 g30 g40 g50 g60 g70
    have g : W (0,0) (0,0) = 2 * W (2,2) (2,2) := by
      linear_combination 2 * g0 - 2 * W (0,0) (0,0) * h2
    rw [g,g10,g20,g30,g40,g50,g60,g70] at htr
    linear_combination htr / 4
  have E : scaled s W = scaled s canonicalSupportingWitness := by
    ext ⟨i,j⟩ ⟨k,l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l
    · change scaled s W (0,0) (0,0) = scaled s canonicalSupportingWitness (0,0) (0,0)
      rw [g0]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
      simp only [hsi]
      ring_nf
      norm_num [h2,show (s:ℂ)^4 = 1/4 by rw [show (4:ℕ)=2*2 by rfl,pow_mul,h2]; norm_num]
    · change scaled s W (0,0) (0,1) = scaled s canonicalSupportingWitness (0,0) (0,1)
      rw [g1]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (0,0) (0,2) = scaled s canonicalSupportingWitness (0,0) (0,2)
      rw [g2]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (0,0) (1,0) = scaled s canonicalSupportingWitness (0,0) (1,0)
      rw [g3]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (0,0) (1,1) = scaled s canonicalSupportingWitness (0,0) (1,1)
      rw [g4]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (0,0) (1,2) = scaled s canonicalSupportingWitness (0,0) (1,2)
      rw [g5]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (0,0) (2,0) = scaled s canonicalSupportingWitness (0,0) (2,0)
      rw [g6]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (0,0) (2,1) = scaled s canonicalSupportingWitness (0,0) (2,1)
      rw [g7]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (0,0) (2,2) = scaled s canonicalSupportingWitness (0,0) (2,2)
      rw [g8]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (0,1) (0,0) = scaled s canonicalSupportingWitness (0,1) (0,0)
      rw [g9]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (0,1) (0,1) = scaled s canonicalSupportingWitness (0,1) (0,1)
      rw [g10]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (0,1) (0,2) = scaled s canonicalSupportingWitness (0,1) (0,2)
      rw [g11]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (0,1) (1,0) = scaled s canonicalSupportingWitness (0,1) (1,0)
      rw [g12]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
      simp only [hsi]
      ring_nf
      norm_num [h2,show (s:ℂ)^4 = 1/4 by rw [show (4:ℕ)=2*2 by rfl,pow_mul,h2]; norm_num]
    · change scaled s W (0,1) (1,1) = scaled s canonicalSupportingWitness (0,1) (1,1)
      rw [g13]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (0,1) (1,2) = scaled s canonicalSupportingWitness (0,1) (1,2)
      rw [g14]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (0,1) (2,0) = scaled s canonicalSupportingWitness (0,1) (2,0)
      rw [g15]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (0,1) (2,1) = scaled s canonicalSupportingWitness (0,1) (2,1)
      rw [g16]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (0,1) (2,2) = scaled s canonicalSupportingWitness (0,1) (2,2)
      rw [g17]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (0,2) (0,0) = scaled s canonicalSupportingWitness (0,2) (0,0)
      rw [g18]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (0,2) (0,1) = scaled s canonicalSupportingWitness (0,2) (0,1)
      rw [g19]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (0,2) (0,2) = scaled s canonicalSupportingWitness (0,2) (0,2)
      rw [g20]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (0,2) (1,0) = scaled s canonicalSupportingWitness (0,2) (1,0)
      rw [g21]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (0,2) (1,1) = scaled s canonicalSupportingWitness (0,2) (1,1)
      rw [g22]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (0,2) (1,2) = scaled s canonicalSupportingWitness (0,2) (1,2)
      rw [g23]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (0,2) (2,0) = scaled s canonicalSupportingWitness (0,2) (2,0)
      rw [g24]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
      simp only [hsi]
      ring_nf
      norm_num [h2,show (s:ℂ)^4 = 1/4 by rw [show (4:ℕ)=2*2 by rfl,pow_mul,h2]; norm_num]
    · change scaled s W (0,2) (2,1) = scaled s canonicalSupportingWitness (0,2) (2,1)
      rw [g25]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (0,2) (2,2) = scaled s canonicalSupportingWitness (0,2) (2,2)
      rw [g26]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (1,0) (0,0) = scaled s canonicalSupportingWitness (1,0) (0,0)
      rw [g27]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (1,0) (0,1) = scaled s canonicalSupportingWitness (1,0) (0,1)
      rw [g28]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
      simp only [hsi]
      ring_nf
      norm_num [h2,show (s:ℂ)^4 = 1/4 by rw [show (4:ℕ)=2*2 by rfl,pow_mul,h2]; norm_num]
    · change scaled s W (1,0) (0,2) = scaled s canonicalSupportingWitness (1,0) (0,2)
      rw [g29]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (1,0) (1,0) = scaled s canonicalSupportingWitness (1,0) (1,0)
      rw [g30]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (1,0) (1,1) = scaled s canonicalSupportingWitness (1,0) (1,1)
      rw [g31]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (1,0) (1,2) = scaled s canonicalSupportingWitness (1,0) (1,2)
      rw [g32]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (1,0) (2,0) = scaled s canonicalSupportingWitness (1,0) (2,0)
      rw [g33]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (1,0) (2,1) = scaled s canonicalSupportingWitness (1,0) (2,1)
      rw [g34]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (1,0) (2,2) = scaled s canonicalSupportingWitness (1,0) (2,2)
      rw [g35]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (1,1) (0,0) = scaled s canonicalSupportingWitness (1,1) (0,0)
      rw [g36]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (1,1) (0,1) = scaled s canonicalSupportingWitness (1,1) (0,1)
      rw [g37]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (1,1) (0,2) = scaled s canonicalSupportingWitness (1,1) (0,2)
      rw [g38]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (1,1) (1,0) = scaled s canonicalSupportingWitness (1,1) (1,0)
      rw [g39]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (1,1) (1,1) = scaled s canonicalSupportingWitness (1,1) (1,1)
      rw [g40]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (1,1) (1,2) = scaled s canonicalSupportingWitness (1,1) (1,2)
      rw [g41]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (1,1) (2,0) = scaled s canonicalSupportingWitness (1,1) (2,0)
      rw [g42]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (1,1) (2,1) = scaled s canonicalSupportingWitness (1,1) (2,1)
      rw [g43]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (1,1) (2,2) = scaled s canonicalSupportingWitness (1,1) (2,2)
      rw [g44]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (1,2) (0,0) = scaled s canonicalSupportingWitness (1,2) (0,0)
      rw [g45]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (1,2) (0,1) = scaled s canonicalSupportingWitness (1,2) (0,1)
      rw [g46]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (1,2) (0,2) = scaled s canonicalSupportingWitness (1,2) (0,2)
      rw [g47]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (1,2) (1,0) = scaled s canonicalSupportingWitness (1,2) (1,0)
      rw [g48]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (1,2) (1,1) = scaled s canonicalSupportingWitness (1,2) (1,1)
      rw [g49]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (1,2) (1,2) = scaled s canonicalSupportingWitness (1,2) (1,2)
      rw [g50]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (1,2) (2,0) = scaled s canonicalSupportingWitness (1,2) (2,0)
      rw [g51]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (1,2) (2,1) = scaled s canonicalSupportingWitness (1,2) (2,1)
      rw [g52]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (1,2) (2,2) = scaled s canonicalSupportingWitness (1,2) (2,2)
      rw [g53]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (2,0) (0,0) = scaled s canonicalSupportingWitness (2,0) (0,0)
      rw [g54]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (2,0) (0,1) = scaled s canonicalSupportingWitness (2,0) (0,1)
      rw [g55]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (2,0) (0,2) = scaled s canonicalSupportingWitness (2,0) (0,2)
      rw [g56]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
      simp only [hsi]
      ring_nf
      norm_num [h2,show (s:ℂ)^4 = 1/4 by rw [show (4:ℕ)=2*2 by rfl,pow_mul,h2]; norm_num]
    · change scaled s W (2,0) (1,0) = scaled s canonicalSupportingWitness (2,0) (1,0)
      rw [g57]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (2,0) (1,1) = scaled s canonicalSupportingWitness (2,0) (1,1)
      rw [g58]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (2,0) (1,2) = scaled s canonicalSupportingWitness (2,0) (1,2)
      rw [g59]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (2,0) (2,0) = scaled s canonicalSupportingWitness (2,0) (2,0)
      rw [g60]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (2,0) (2,1) = scaled s canonicalSupportingWitness (2,0) (2,1)
      rw [g61]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (2,0) (2,2) = scaled s canonicalSupportingWitness (2,0) (2,2)
      rw [g62]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (2,1) (0,0) = scaled s canonicalSupportingWitness (2,1) (0,0)
      rw [g63]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (2,1) (0,1) = scaled s canonicalSupportingWitness (2,1) (0,1)
      rw [g64]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (2,1) (0,2) = scaled s canonicalSupportingWitness (2,1) (0,2)
      rw [g65]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (2,1) (1,0) = scaled s canonicalSupportingWitness (2,1) (1,0)
      rw [g66]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (2,1) (1,1) = scaled s canonicalSupportingWitness (2,1) (1,1)
      rw [g67]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (2,1) (1,2) = scaled s canonicalSupportingWitness (2,1) (1,2)
      rw [g68]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (2,1) (2,0) = scaled s canonicalSupportingWitness (2,1) (2,0)
      rw [g69]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (2,1) (2,1) = scaled s canonicalSupportingWitness (2,1) (2,1)
      rw [g70]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (2,1) (2,2) = scaled s canonicalSupportingWitness (2,1) (2,2)
      rw [g71]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (2,2) (0,0) = scaled s canonicalSupportingWitness (2,2) (0,0)
      rw [g72]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (2,2) (0,1) = scaled s canonicalSupportingWitness (2,2) (0,1)
      rw [g73]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (2,2) (0,2) = scaled s canonicalSupportingWitness (2,2) (0,2)
      rw [g74]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (2,2) (1,0) = scaled s canonicalSupportingWitness (2,2) (1,0)
      rw [g75]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (2,2) (1,1) = scaled s canonicalSupportingWitness (2,2) (1,1)
      rw [g76]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (2,2) (1,2) = scaled s canonicalSupportingWitness (2,2) (1,2)
      rw [g77]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (2,2) (2,0) = scaled s canonicalSupportingWitness (2,2) (2,0)
      rw [g78]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (2,2) (2,1) = scaled s canonicalSupportingWitness (2,2) (2,1)
      rw [g79]
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
    · change scaled s W (2,2) (2,2) = scaled s canonicalSupportingWitness (2,2) (2,2)
      norm_num [scaled,d,ht,canonicalSupportingWitness,partialTranspose,rankOne,canonicalWitnessVec,← hs,-Complex.ofReal_inv,Complex.star_def]
  ext i j
  exact mul_left_cancel₀ (dn i) (mul_right_cancel₀ (dn j) (congrFun (congrFun E i) j))

end OpenQuantumProblem15.Rigid
namespace OpenQuantumProblem15

theorem canonical_plane_unique_supporting_witness
    (W : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)
    (hW : IsProductPositive W) (htr : W.trace = 1)
    (heq : (star canonicalVec1 ⬝ᵥ W.mulVec canonicalVec1).re +
           (star canonicalVec2 ⬝ᵥ W.mulVec canonicalVec2).re = -(Real.sqrt 2)⁻¹) :
    W = canonicalSupportingWitness :=
  Rigid.finish W htr _ rfl (Rigid.impose W hW htr heq) (Rigid.scale_bp hW _)

end OpenQuantumProblem15
