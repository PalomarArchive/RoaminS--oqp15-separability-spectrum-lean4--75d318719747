module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Mathlib

@[expose] public section

namespace OpenQuantumProblem15.Bounds

theorem six_test (x y z w v u : ℝ)
    (hu : 0 ≤ u) (hv : u ≤ v) (hw : v ≤ w) (hz : w ≤ z) (hy : z ≤ y) (hx : y ≤ x)
    (test : ∀ a b c d : ℝ, x*a*b+y*a*c+z*a*d+w*b*c+v*b*d+u*c*d ≤
      a^2+b^2+c^2+d^2) :
    x^2+y^2+z^2+w^2+v^2+u^2 ≤ 4 ∧ 6*u ≤ 4 := by
  have H : x+y+z+w+v+u ≤ 4 := by linarith [test 1 1 1 1]
  have X : x ≤ 2 := by linarith [test 1 1 0 0]
  have V := hu.trans hv
  have W := V.trans hw
  have Z := W.trans hz
  have Y := Z.trans hy
  have hS : x^2+y^2+z^2+w^2+v^2+u^2 ≤ x^2+(4-x)*y := by
    have Hs := mul_le_mul_of_nonneg_right H Y
    linarith [mul_le_mul_of_nonneg_left hy Z,
      mul_le_mul_of_nonneg_left (hz.trans hy) W,
      mul_le_mul_of_nonneg_left (hw.trans (hz.trans hy)) V,
      mul_le_mul_of_nonneg_left (hv.trans (hw.trans (hz.trans hy))) hu]
  refine ⟨?_, by linarith⟩
  rcases le_total x 1 with h|h
  · have Hs := mul_le_mul_of_nonneg_left hx (show 0 ≤ 4-x by linarith)
    linarith
  rcases le_total (2*x+y) 3 with h3|h3
  · have Hs := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4-x by linarith)
    have Hq := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 8-3*x by linarith)
    linarith
  have hA := test 2 x y z
  have hB := mul_le_mul_of_nonneg_left (hz.trans hy) (mul_nonneg W (Y.trans hx))
  have hC := mul_le_mul_of_nonneg_left (hw.trans hz) (mul_nonneg V (Y.trans hx))
  have hD := mul_le_mul_of_nonneg_left (hv.trans (hw.trans hz)) (mul_nonneg hu Y)
  have he : 0 ≤ w^2+v^2-2*u^2 := by nlinarith [hv.trans hw]
  have hf := mul_nonneg (sub_nonneg.mpr h) he
  have hg := mul_le_mul_of_nonneg_right h3 (sq_nonneg u)
  linarith only [hA,hB,hC,hD,hf,hg]

/-- A rank r spectral defect with energy at most m^2/r on the first r excesses. -/
theorem rank_energy (n m r s q X L : ℝ) (hn : 3 ≤ n) (hm : 0 < m)
    (hr : 0 < r) (hr' : 2*r ≤ (n-1)*m) (hs : 0 ≤ s)
    (hq : s^2 ≤ r*q) (hQ : m*q+s^2 ≤ m*(n+1)*s)
    (hX : r*X ≤ m^2) (hV : 0 ≤ q-2*s+r)
    (hC : L^2 ≤ X*(q-2*s+r)) : L ≤ n*m-s := by
  have hA : 0 ≤ (n+1)*m*r-(r+m)*s := by
    rcases hs.eq_or_lt with h|h
    · rw [← h]
      have h' : 0 < n+1 := by linarith
      linarith [mul_pos (mul_pos h' hm) hr]
    · apply nonneg_of_mul_nonneg_left _ h
      linarith only [mul_le_mul_of_nonneg_left hq hm.le, mul_le_mul_of_nonneg_left hQ hr.le]
  have hB : 0 ≤ (n-1)*m-s := by
    apply nonneg_of_mul_nonneg_left _ (add_pos hr hm)
    linarith only [hA, mul_le_mul_of_nonneg_left hr' hm.le]
  have HE : r*L^2 ≤ r*(n*m-s)^2 := by
    linarith only [mul_nonneg hA hB, mul_le_mul_of_nonneg_left hC hr.le,
      mul_le_mul_of_nonneg_right hX hV, mul_le_mul_of_nonneg_left hQ hm.le]
  have HL := le_of_mul_le_mul_left HE hr
  nlinarith

end OpenQuantumProblem15.Bounds

#print axioms OpenQuantumProblem15.Bounds.six_test
#print axioms OpenQuantumProblem15.Bounds.rank_energy

namespace OpenQuantumProblem15.Bounds

/-- Energy added by the block of h entries ending at h(h+1)/2. -/
theorem next_block (h t E : ℝ) (hh : 4 ≤ h) (ht : 0 ≤ t)
    (h1 : E ≤ h*t^2) (h2 : E ≤ t*(h+1-h*(h-1)*t/2)) :
    h*E ≤ 4 := by
  have hp : 0 ≤ h := by linarith
  rcases le_total (h*t) 2 with H|H
  · have hs := mul_nonneg (sub_nonneg.mpr H)
      (show 0 ≤ 2+h*t by positivity)
    linarith only [hs,mul_le_mul_of_nonneg_left h1 hp]
  · have hs := mul_nonneg (sub_nonneg.mpr H)
      (show 0 ≤ (h-1)*(h*t)-4 by nlinarith)
    linarith only [hs,mul_le_mul_of_nonneg_left h2 hp]

/-- The uniform energy-four conjecture already fails for an eight by eight cut. -/
theorem outlier :
    ∃ x t : ℝ, 0 < t ∧ t < x ∧ x < 2 ∧
      (2-x)*(2-5*t) > 12*t^2 ∧ x^2+27*t^2 > 4 ∧
      63*(64+2*(x+27*t)+x^2+27*t^2) > (64+x+27*t)^2 := by
  refine ⟨39987/20000, 1/100, ?_⟩
  norm_num

end OpenQuantumProblem15.Bounds

#print axioms OpenQuantumProblem15.Bounds.next_block
#print axioms OpenQuantumProblem15.Bounds.outlier

namespace OpenQuantumProblem15.Bounds

theorem ten_cut (x y z w t : ℝ)
    (A : 0 ≤ x-y) (B : 0 ≤ y-z) (C : 0 ≤ z-w) (D : 0 ≤ w-t) (E : 0 ≤ t)
    (F : 0 ≤ 2-x) (G : 0 ≤ 3-(x+y+z)) (H : 0 ≤ 4-(x+y+z)-w-2*t)
    (I : 0 ≤ 6-3*x-2*y-z) :
    x^2+y^2+z^2+w*(4-(x+y+z))+t ≤ 4 := by
  linarith only [mul_nonneg A B, mul_nonneg A C, mul_nonneg A D, mul_nonneg A I,
    mul_nonneg B C, mul_nonneg B F, mul_nonneg B I, mul_nonneg C F, mul_nonneg C G,
    mul_nonneg D G, mul_nonneg D I, mul_nonneg E I, mul_nonneg F H]

end OpenQuantumProblem15.Bounds
#print axioms OpenQuantumProblem15.Bounds.ten_cut
