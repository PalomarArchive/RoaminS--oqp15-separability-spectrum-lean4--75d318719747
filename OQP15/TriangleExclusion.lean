module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleMeet
public import OQP15.TriangleStrict

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

open Triangle

theorem Triangle.no_aligned {t₁ t₂ t₃ : ℝ} {w : Idx → ℝ} {D : Big} {t b : ℝ}
    (h : Near t₁ t₂ t₃ w) (hD : D ∈ unitaryGroup _ ℂ)
    (hw : IsProductPositive (modelW D w)) (ht : Top (modelW D w))
    (ha : Aligned (modelW D w) t b) : False := by
  obtain ⟨q,hq,h0,h1⟩ := meet D
  have he := two_complement h hD (negV q) h0 h1
  obtain ⟨hd,hk⟩ := strict_margin h hD hw ht ha
  have hp := lt_trans (by norm_num : (0:ℝ) < 529/1000) (model_big h hD hw ht ha).1
  exact (not_lt.mpr he) (blade_strict ha hw ht (model_trace hD h.mass) hp (arm_side q) (q 2)
    (negV_nonzero q hq) hd hk)

theorem contact_triangle_no_bp_witness_3x3
    (t₁ t₂ t₃ : ℝ) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht₃ : 0 ≤ t₃) (htsum : t₁ + t₂ + t₃ = 1)
    (w : Fin 3 × Fin 3 → ℝ) (hwsum : ∑ i, w i = 1)
    (hnear : ∀ i, |w i - (t₁ * contactCornerW5 i + t₂ * contactCornerV7 i + t₃ * contactCornerV8 i)| ≤
      (1 : ℝ) / 100000)
    (U : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ) :
    ¬ IsProductPositive (U * Matrix.diagonal (fun i => (w i : ℂ)) * star U) := by
  intro hw
  have h : Near t₁ t₂ t₃ w := ⟨ht₁,ht₂,ht₃,htsum,hwsum,hnear⟩
  obtain ⟨D,hD,hd,ht⟩ := model_top (w:=w) hU hw
  obtain ⟨B,hB,hb,hb',t,b,ha⟩ := rotate_links hD hd ht
  exact Triangle.no_aligned h hB hb hb' ha

#print axioms contact_triangle_no_bp_witness_3x3

end OpenQuantumProblem15
