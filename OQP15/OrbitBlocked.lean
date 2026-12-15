module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.OrbitMetric
public import OQP15.OrbitToll

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace OrbitWeight
open RankTwo

variable {x y : V} {ξ : ℝ}

theorem basic_cost (h : Contact x y) (ha : Aligned x y) (hξ : 0 ≤ ξ)
    (hf : Stuck x y (ξ/C₀)) :
    Fan.Denied C₀ ((1-tailMass x)/2) (2*C₀*ξ*tailMass x) (spread y) := by
  let g := (1-tailMass x)/2
  have hg : 0 < g := half_pos (sub_pos.mpr (nonzero_mass h ha))
  have he : 2*g-‖x (0,2)‖^2=corner x := by
    rw [← partsY,corner]
    unfold g
    ring
  have hp : Assigned x g g :=
    ⟨hg.le,hg,by linarith only [he,corner_nonneg h],by rw [he,mul_comm]⟩
  apply metric_denied h ha hf (div_nonneg hξ pos.le) hp
  intro hl
  have hc := pos
  have ht : toe x ≤ tailMass x := le_add_of_nonneg_left (sq_nonneg _)
  have hq : C₀*(C₀-g)-ξ*tailMass x>0 := by
    have hu := mul_lt_mul_of_pos_right hl hc
    change (g+2*C₀*ξ*tailMass x)*C₀ < _ at hu
    linarith only [hu,congrArg (fun a : ℝ => a*ξ*tailMass x) half]
  have hk : 0 < K x C₀ (ξ/C₀) g := by
    apply pos_of_mul_pos_right _ hc.le
    rw [times_k]
    linarith only [hq,mul_le_mul_of_nonneg_left ht hξ]
  refine ⟨hk,?_⟩
  apply le_of_mul_le_mul_right _ (mul_pos hc hk)
  rw [times_h _ _ _ hk,show 2*C₀*ξ*tailMass x*(C₀*K x C₀ (ξ/C₀) g)=
      ξ*tailMass x*K x C₀ (ξ/C₀) g by
        linear_combination 2*ξ*tailMass x*K x C₀ (ξ/C₀) g*half]
  have hz : 0 ≤ toe x := sq_nonneg _
  unfold K
  have hc' : ξ/C₀*tailMass x ≤ C₀-g := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hc).mpr (by linarith only [hq])
  linarith only [mul_le_mul_of_nonneg_left hc' (mul_nonneg hξ hz)]

theorem blocked (h : Contact x y) (ha : Aligned x y) (hξ : 0 ≤ ξ)
    (hf : Stuck x y (ξ/C₀)) :
    Fan.Blocked (tailMass x) (tailMass (trn x)) (toe x) C₀ ξ (spread y) := by
  refine ⟨basic_cost h ha hξ hf,?_⟩
  intro s hs _ hk hm
  have hc := pos
  have hs' : 0 < s := lt_of_lt_of_le (half_pos (sub_pos.mpr (nonzero_mass h ha))) hs
  rw [partsY] at hk ⊢
  have hp : Assigned x (corner x*s/(2*s-‖x (0,2)‖^2)) s :=
    ⟨div_nonneg (mul_nonneg (corner_nonneg h) hs'.le) (sub_pos.mpr hk).le,
      hs',hk.le,div_mul_cancel₀ _ (sub_pos.mpr hk).ne'⟩
  apply metric_denied h ha hf (div_nonneg hξ hc.le) hp
  intro _
  have hb : 0 < K x C₀ (ξ/C₀) s := by
    apply pos_of_mul_pos_right _ hc.le
    rw [times_k]
    exact sub_pos.mpr hm
  refine ⟨hb,le_of_eq ((eq_div_iff (sub_pos.mpr hm).ne').mpr ?_)⟩
  rw [← times_k,times_h _ _ _ hb]

end OrbitWeight

namespace RankTwo
open OrbitWeight

theorem phase_proof : PhaseReduction := by
  intro x y h ha
  obtain ⟨U,hu⟩ := endpoint h ha
  have he := (value_price pos half h ha U).nonneg
  exact ⟨U,blocked h ha he hu,obstruction h ha he hu⟩

end RankTwo
end OpenQuantumProblem15
