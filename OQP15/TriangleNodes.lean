module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleRadii

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle

abbrev Pt := ℂ → ℂ → ℂ
noncomputable def four (y : ℂ) (f : ℂ → ℂ) :=
  (f y + f (-y) + f (Complex.I*y) + f (-(Complex.I*y))) / 4

noncomputable def sixth (s : ℝ) (F : Pt) :=
  let x := (shiftR s:ℂ)
  let y := (Real.sqrt (spanR s):ℂ)
  (prob s:ℂ) * four y (F x) + (1-(prob s:ℂ)) *
    ((F (x+Complex.I*y) 0 + F (x-Complex.I*y) 0)/2)

noncomputable def twelve (F : Pt) :=
  (mix:ℂ)*sixth lo F + (1-(mix:ℂ))*sixth hi F

theorem sixth_pos {s : ℝ} (hs : s=lo ∨ s=hi) {F : Pt} (hf : ∀ z y, 0 ≤ (F z y).re) :
    0 ≤ (sixth s F).re := by
  obtain ⟨_,hp,hq,_⟩ := radial hs
  have hh : 1 - (prob s:ℂ) = ((1-prob s:ℝ):ℂ) := by simp
  simp only [sixth,hh,Complex.add_re,Complex.re_ofReal_mul]
  apply add_nonneg
  · apply mul_nonneg hp.le
    simp only [four,Complex.div_ofNat_re,Complex.add_re]
    exact div_nonneg (add_nonneg (add_nonneg (add_nonneg (hf _ _) (hf _ _))
      (hf _ _)) (hf _ _)) (by norm_num)
  apply mul_nonneg (sub_nonneg.mpr hq.le)
  rw [Complex.div_ofNat_re,Complex.add_re]
  exact div_nonneg (add_nonneg (hf _ _) (hf _ _)) (by norm_num)

theorem twelve_pos {F : Pt} (hf : ∀ z y, 0 ≤ (F z y).re) : 0 ≤ (twelve F).re := by
  rw [twelve,show 1-(mix:ℂ) = ((1-mix:ℝ):ℂ) by simp,Complex.add_re,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  exact add_nonneg (mul_nonneg mix_bounds.1.le (sixth_pos (.inl rfl) hf))
    (mul_nonneg (sub_nonneg.mpr mix_bounds.2.le) (sixth_pos (.inr rfl) hf))

theorem twelve_sum {ι : Type} [Fintype ι] (F : ι → Pt) :
    twelve (fun z y => ∑ i, F i z y) = ∑ i, twelve (F i) := by
  simp only [twelve,sixth,four,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div]

theorem twelve_mul (F : Pt) (a : ℂ) :
    twelve (fun z y => F z y * a) = twelve F * a := by
  simp only [twelve,sixth,four]
  ring

noncomputable def mono (p q r t : ℕ) (z y : ℂ) := z^p * star z^q * (y^r * star y^t)

theorem real_star (x : ℝ) : star (x:ℂ) = (x:ℂ) := by simp
theorem imag_star : star Complex.I = -Complex.I := by simp

theorem four_cancel (y : ℂ) (r t : ℕ) (hr : r ≤ 2) (ht : t ≤ 2) (h : r ≠ t) :
    four y (fun b => b^r * star b^t) = 0 := by
  interval_cases r <;> interval_cases t <;> try exact (h rfl).elim
  all_goals
    simp only [four,star_neg,star_mul,imag_star,pow_zero,pow_one]
    ring_nf
  all_goals simp [Complex.I_sq]

end Triangle

end OpenQuantumProblem15
