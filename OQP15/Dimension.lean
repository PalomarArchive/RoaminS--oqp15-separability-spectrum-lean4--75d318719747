module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Mathlib

@[expose] public section

namespace OpenQuantumProblem15.Bounds

theorem three_test (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (test : ∀ i j k : ℝ, x*i*j+y*i*k+z*j*k ≤ i^2+j^2+k^2) :
    x^2+y^2+z^2+x*y*z ≤ 4 := by
  have hx2 : x ≤ 2 := by linarith [test 1 1 0]
  rcases hx2.eq_or_lt with h|h
  · subst x
    have H := test 1 1 ((y+z)/2)
    have h0 : y + z = 0 := by nlinarith [sq_nonneg (y+z)]
    have hy0 : y = 0 := by linarith
    have hz0 : z = 0 := by linarith
    norm_num [hy0,hz0]
  · have H := test ((x*(2*z+x*y)+y*(4-x^2))/2) (2*z+x*y) (4-x^2)
    have H' : (4-x^2)*(x^2+y^2+z^2+x*y*z-4) ≤ 0 := by linarith only [H]
    have hp : 0 < 4-x^2 := by nlinarith
    by_contra! hbad
    exact (mul_pos hp (sub_pos.mpr hbad)).not_ge H'

theorem top_four (x y z w : ℝ)
    (hw : 0 ≤ w) (h1 : w ≤ z) (h2 : z ≤ y) (h3 : y ≤ x)
    (ht : x^2+y^2+z^2+x*y*z ≤ 4) :
    x^2+y^2+z^2+w^2 ≤ 4 ∧ w ≤ 1 := by
  have hz := hw.trans h1
  have hy := hz.trans h2
  have hx := hy.trans h3
  have hxy := mul_nonneg hx hy
  have hc : x^2+y^2+z^2+w^2 ≤ 4 := by
    rcases le_total x 1 with h|h
    · nlinarith [h2.trans h3, h1.trans (h2.trans h3)]
    · have hA := mul_le_mul h2 h1 hw hy
      have hB := mul_le_mul_of_nonneg_right h (mul_nonneg hy hz)
      nlinarith [mul_le_mul_of_nonneg_left h1 hz, mul_le_mul_of_nonneg_right h2 hz]
  exact ⟨hc, by nlinarith [h1.trans h2, h1.trans (h2.trans h3)]⟩

/-- Scalar core for n ≤ m. A bound on the first m spectral excesses
and the contraction moment already imply the full trace inequality. -/
theorem dimension_bound {m : ℕ} (n : ℝ) (hn : 3 ≤ n) (hm : 0 < (m : ℝ))
    (k x : Fin m → ℝ) (s : ℝ) (hs : ∑ i, k i = s)
    (hpos : 0 ≤ s)
    (hmoment : (m:ℝ)*(∑ i, (k i)^2) + s^2 ≤ (m:ℝ)*(n+1)*s)
    (hspec : ∑ i, (x i)^2 ≤ (m:ℝ)) :
    ∑ i, k i*(1+x i) ≤ n*m+∑ i, x i := by
  have var : 0 ≤ ∑ i, ((m:ℝ)*k i-s)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  simp only [sub_sq, mul_pow, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hs, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at var
  have hcs : s^2 ≤ (m:ℝ)*(∑ i, (k i)^2) := by
    apply le_of_mul_le_mul_left _ hm
    linarith
  have ha : 0 ≤ (m:ℝ)*(n+1)-2*s := by
    rcases hpos.eq_or_lt with h|h
    · rw [← h]
      nlinarith
    · apply nonneg_of_mul_nonneg_left _ h
      linarith
  have hb : 0 ≤ (m:ℝ)*(n-1)-s := by nlinarith
  have hp := mul_nonneg ha hb
  have hu : 0 < n*m-s := by nlinarith
  have hz := mul_le_mul_of_nonneg_left hspec (sq_nonneg (n*m-s))
  have aux : 0 ≤ ∑ i, ((m:ℝ)*(k i-1)-(n*m-s)*x i)^2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hid (i : Fin m) :
      ((m:ℝ)*(k i-1)-(n*m-s)*x i)^2 =
      (m:ℝ)^2*(k i)^2-2*(m:ℝ)^2*k i+(m:ℝ)^2 +
      (n*m-s)^2*(x i)^2-2*m*(n*m-s)*(k i*(1+x i))+
      2*m*(n*m-s)*k i+2*m*(n*m-s)*x i := by ring
  simp only [hid, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at aux
  apply le_of_mul_le_mul_left _ (show 0 < 2*(m:ℝ)*(n*m-s) by positivity)
  linarith only [aux, hz, mul_le_mul_of_nonneg_left hmoment hm.le,
    mul_nonneg hm.le hp]

end OpenQuantumProblem15.Bounds
