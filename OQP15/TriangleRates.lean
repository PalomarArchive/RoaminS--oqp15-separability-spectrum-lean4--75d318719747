module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleParts

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {c s a g d t u : ℝ}

theorem spill_rate (hc : 272/1000 ≤ c) (hg : 0 ≤ g)
    (hl : c^2*g ≤ 3/4*(332/10000)^2) : g ≤ 112/10000 := by
  have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hc 2) hg
  linarith

theorem narrow (hc : 272/1000 ≤ c) (hs : 0 ≤ s) (hg : g ≤ 112/10000)
    (hd : c*s ≤ 332/10000) (he : s*(1-s) ≤ 332/10000+g) : s < 47/1000 := by
  have hh : s ≤ 123/1000 := by linarith only [hd,mul_le_mul_of_nonneg_right hc hs]
  by_contra! h
  nlinarith only [he,hg,mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 953/1000-s by linarith)]

theorem exchange (hc : 272/1000 ≤ c) (hc' : c ≤ 551/1000)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hs : 0 ≤ s) (hs' : s ≤ 47/1000)
    (hg : g ≤ 112/10000)
    (hmin : 2*(1379/10000)^2 ≤ s^2+t^2+g)
    (hprod : 4*t*u ≤ 332/10000+g)
    (hcost : c*(1-c) + (1-c)*s/2 - s^2/2 - (332/10000)/2 - g/2 ≤ t^2 + u^2) :
    410/1000 < t ∧ u < 272/10000 := by
  have ht0 : 155/1000 < t := by
    by_contra! h
    linarith only [hmin,hg,pow_le_pow_left₀ hs hs' 2,pow_le_pow_left₀ ht h 2]
  have hu0 : u < 72/1000 := by
    linarith only [hprod,hg,mul_le_mul_of_nonneg_right ht0.le hu]
  have h1 : 198/1000 ≤ c*(1-c) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ 728/1000-c by linarith)]
  have hh : 410/1000 < t := by
    by_contra! h
    linarith only [h1,hcost,hg,mul_nonneg hs (show 0 ≤ 1-c-s by linarith),
      pow_le_pow_left₀ ht h 2,pow_le_pow_left₀ hu hu0.le 2]
  exact ⟨hh,by linarith only [hprod,hg,mul_le_mul_of_nonneg_right hh.le hu]⟩

theorem dichotomy (hc : c ≤ 551/1000) (ht : 0 ≤ t) (hu : 0 ≤ u) (hu' : u < 272/10000)
    (hs : 0 ≤ s) (hs' : s ≤ 47/1000) (hg : 0 ≤ g)
    (hl : c^2*g ≤ 3/4*(332/10000)^2)
    (hprod : 4*t*u ≤ 332/10000+g)
    (hcost : c*(1-c) + (1-c)*s/2 - s^2/2 - (332/10000)/2 - g/2 ≤ t^2 + u^2)
    (hv : (c-4134/10000)*(5334/10000-c) ≤ u^2) :
    c < 421/1000 ∨ (529/1000 < c ∧ u < 192/10000) := by
  by_cases hh : c < 421/1000
  · exact Or.inl hh
  right
  have h0 : 1/2 ≤ c := by
    by_contra! h
    linarith only [hv,pow_le_pow_left₀ hu hu'.le 2,mul_nonneg
      (sub_nonneg.mpr (le_of_not_gt hh)) (show 0 ≤ 5258/10000-c by linarith)]
  have hg' : g ≤ 331/100000 := by
    linarith only [hl,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h0 2) hg]
  have ht' : 476/1000 < t := by
    by_contra! h
    linarith only [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ c - 449/1000 by linarith),
      hcost,hg',mul_nonneg hs (show 0 ≤ 1-c-s by linarith),
      pow_le_pow_left₀ ht h 2,pow_le_pow_left₀ hu hu'.le 2]
  have hu0 : u < 192/10000 := by
    linarith only [hprod,hg',mul_le_mul_of_nonneg_right ht'.le hu]
  refine ⟨?_,hu0⟩
  by_contra! h
  linarith only [hv,pow_le_pow_left₀ hu hu0.le 2,mul_nonneg
    (sub_nonneg.mpr h) (show 0 ≤ c-4178/10000 by linarith)]

end Triangle

end OpenQuantumProblem15
