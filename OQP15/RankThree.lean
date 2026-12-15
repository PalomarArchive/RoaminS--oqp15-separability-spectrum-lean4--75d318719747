module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Mathlib

@[expose] public section

namespace OpenQuantumProblem15.RankThree

/-- After normalization by the product maximum, the weights are 2+a, 2-b, 2-c.
The first two inequalities come from the phase tests with weights 111 and 210. -/
theorem polygon (a b c : ℝ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hc : b ≤ c) (hs : a ≤ b+c)
    (h1 : 0 ≤ -2*a+a^2+b^2+c^2+(a-b-c)^2/3)
    (h2 : 0 ≤ 8*a^2-2*a*b-24*a+2*b^2+9*b+6) :
    2*a ≤ b+c ∧ (a ≤ 3/5 → 2*a-3/5 ≤ b) ∧ (3/5 ≤ a → a ≤ b) := by
  have large : 3/5 ≤ a → a ≤ b := by
    intro hl
    by_contra! h
    have hu := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr ha1)
    have hv := mul_nonneg (sub_nonneg.mpr h.le) hb
    linarith
  have small : a ≤ 3/5 → 2*a-3/5 ≤ b := by
    intro hl
    by_contra! h
    have ht : 3/10 ≤ a := by linarith
    have hu := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hl)
    have hv := mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ 2*b+2*a+39/5 by linarith)
    linarith
  refine ⟨?_, small, large⟩
  rcases le_total (3/5 : ℝ) a with h|h
  · linarith [large h]
  · by_contra! hbad
    have hpos : 0 < a := by linarith
    have hcb : c ≤ 3/5 := by linarith [small h]
    have hbb : b ≤ 3/5 := by linarith
    have hsq := mul_nonneg (sub_nonneg.mpr h) ha
    have he := mul_nonneg (show 0 ≤ 2*a-(b+c) by linarith) (show 0 ≤ b+c by linarith)
    have hbs := mul_nonneg (sub_nonneg.mpr hbb) hb
    have hcs := mul_nonneg (sub_nonneg.mpr hcb) (show 0 ≤ c by linarith)
    linarith

/-- Vertex bounds from three explicit tests of the averaged spectral form. -/
theorem vertices (x y z u v w t : ℝ)
    (hp : ∀ i j k : ℝ, x*i*j+y*i*k+z*j*k ≤ i^2+j^2+k^2)
    (hz : 0 ≤ z) (ht : 0 ≤ t)
    (hu : u = t*(1+x)) (hv : v = t*(1+y)) (hw : w = t*(1+z))
    (hn : u+v+w+6*t = 1) :
    2*(u+v+w) ≤ 1 ∧ 23*u+20*v+14*w ≤ 10 ∧ 3*u+v+w ≤ 1 := by
  have h0 := mul_le_mul_of_nonneg_left (hp 1 1 1) ht
  have h1 := mul_le_mul_of_nonneg_left (hp (5/4) (26/25) (4/5)) ht
  have h2 := mul_le_mul_of_nonneg_left (hp 1 1 0) ht
  have h3 := mul_nonneg ht hz
  constructor
  · linarith
  constructor <;> linarith

theorem interpolate (a b c u v w : ℝ)
    (hu : 0 ≤ u) (hv : w ≤ v) (hw : 0 ≤ w)
    (h0 : 2*(u+v+w) ≤ 1) (h1 : 23*u+20*v+14*w ≤ 10) (h2 : 3*u+v+w ≤ 1)
    (ha1 : a ≤ 1) (hb : 0 ≤ b) (hc : b ≤ c) (hs : a ≤ b+c)
    (hm : 0 ≤ -2*a+a^2+b^2+c^2+(a-b-c)^2/3)
    (hd : 0 ≤ 8*a^2-2*a*b-24*a+2*b^2+9*b+6) :
    (2+a)*u+(2-b)*v+(2-c)*w ≤ 1 := by
  by_cases ha : a ≤ 0
  · linarith [mul_nonpos_of_nonpos_of_nonneg ha hu,
      mul_nonneg hb (show 0 ≤ v by linarith), mul_nonneg (hb.trans hc) hw]
  have hapos : 0 ≤ a := le_of_not_ge ha
  obtain ⟨hbc, hlo, hhi⟩ := polygon a b c hapos ha1 hb hc hs hm hd
  have hsum := mul_le_mul_of_nonneg_right hbc hw
  have hend := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr ha1)
  have htop := mul_le_mul_of_nonneg_left h2 hapos
  rcases le_total (3/5 : ℝ) a with h|h
  · have H := hhi h
    linarith [mul_le_mul_of_nonneg_right H (hw.trans hv),
      mul_le_mul_of_nonneg_right (H.trans hc) hw]
  · have hlo' := hlo h
    rcases le_total a (3/10 : ℝ) with H|H
    · have hleft := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr H)
      have hright := mul_le_mul_of_nonneg_left h1 hapos
      linarith [mul_nonneg hb (sub_nonneg.mpr hv)]
    · have hleft := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr h)
      have hright := mul_le_mul_of_nonneg_left
        (show 13*u+7*v+7*w ≤ 5 by linarith) (sub_nonneg.mpr H)
      linarith [mul_le_mul_of_nonneg_right hlo' (sub_nonneg.mpr hv)]

end OpenQuantumProblem15.RankThree
