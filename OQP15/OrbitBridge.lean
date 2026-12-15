module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.OrbitMonotone
public import OQP15.OrbitDet
public import OQP15.RankTwoSides

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitWeight
open OrbitSOS

theorem fail_reduce {X Y Z C ξ t f F d α : ℝ} {a b c e i j k l : ℂ}
    (hc : 0 < C) (hc2 : C^2=1/2) (ht : 0 ≤ t) (hF : 0 ≤ F)
    (hx : Z ≤ X) (hξ : 0 ≤ ξ)
    (hr : width a b+width c e=F^2) (hf : width b e=f)
    (hs : width i j+width k l=1) (hv : t^2=1/4-‖det2 i j k l‖^2)
    (ho : ip4 a b c e i j k l=0) (ha : α=Real.sqrt (F^2*(1-4*t^2)))
    (bad : ∀ η, ξ ≤ η → η*X < 1/2 → 0 < den Z η →
      ∃ δ : ℂ, ‖δ‖=η*d/den Z η ∧
        let H := toll X Z C η
        let R := determinant i j k l C H * (2-C*(Y-Z)/den Z η) - adjTotal a b c e i j k l δ C H
        0 < R → 0 ≤ leftGap X Z t η →
          R * leftGap X Z t η ≤ ‖corr a b c e i j k l δ C H‖^2) :
    FailedGram X Y Z C ξ t f F d α := by
  intro η he hu hb hp hl hA
  obtain ⟨δ,hδ,hm⟩ := bad η he hu hb
  let H := toll X Z C η
  let R := determinant i j k l C H*(2-C*(Y-Z)/den Z η)-adjTotal a b c e i j k l δ C H
  have hh : 0 ≤ H := div_nonneg
    (mul_nonneg (mul_nonneg hc.le (hξ.trans he)) (sub_nonneg.mpr hx)) hb.le
  have hf' : 0 ≤ f := hf ▸ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have he' : jointR X Y Z C F d t η+H*f ≤ R := by
    have hh' := adj_bound a b c e i j k l δ (h:=H) hc.le ht hF hr hs hv
    change _ ≤ _ - H*width b e at hh'
    rw [hδ,hf] at hh'
    have h₀ := mul_le_mul_of_nonneg_right (det_lower i j k l (C:=C) ht hh hs hv) hp.le
    unfold jointR lowerR R
    change ((C+1/2-H)*(C+1/2)-H*t-t^2)*(2-C*(Y-Z)/den Z η)-
      (C+1/2+t)*(F+η*d/den Z η)^2+H*f ≤ _
    linarith only [hh',h₀]
  apply le_trans (mul_le_mul_of_nonneg_right he' hA)
  apply le_trans (hm ((add_pos_of_pos_of_nonneg hl (mul_nonneg hh hf')).trans_le he') hA)
  apply pow_le_pow_left₀ (norm_nonneg _)
  have h₀ := corr_bound a b c e i j k l δ (h:=H) hc hc2 ht hs hv ho
  unfold width at hr hf
  rw [hr,hf,hδ,← ha] at h₀
  exact h₀

end OrbitWeight

namespace RankTwo
open OrbitWeight OrbitSOS

def GramObstruction (x y : V) (ξ : ℝ) : Prop :=
  let X := tailMass x
  let Y := tailMass (trn x)
  let Z := toe x
  let C := (Real.sqrt 2)⁻¹
  let a := x (0,0)
  let b := x (0,1)
  let c := x (1,0)
  let e := x (1,1)
  let i := y (0,0)
  let j := y (0,1)
  let k := y (1,0)
  let l := y (1,1)
  ∀ η, ξ ≤ η → η*X < 1/2 → 0 < den Z η →
    ∃ δ : ℂ, ‖δ‖=η*offset x/den Z η ∧
      let H := toll X Z C η
      let R := determinant i j k l C H * (2-C*(Y-Z)/den Z η) - adjTotal a b c e i j k l δ C H
      0 < R → 0 ≤ leftGap X Z (spread y) η →
        R * leftGap X Z (spread y) η ≤ ‖corr a b c e i j k l δ C H‖^2

theorem miss_of_gram {x y : V} (h : Contact x y) (ha : Aligned x y)
    {ξ : ℝ} (hξ : 0 ≤ ξ) (hg : GramObstruction x y ξ) : Miss x y ξ := by
  have hh : width (x (0,0)) (x (0,1))+width (x (1,0)) (x (1,1))=(Real.sqrt (corner x))^2 := by
    have hn := unit_sum h.frame.le
    rw [ha.2.1,ha.2.2,norm_zero] at hn
    rw [Real.sq_sqrt (corner_nonneg h)]
    simp only [width,corner,tailMass,trn,toe,Prod.swap_prod_mk]
    linarith only [hn]
  have hu : width (y (0,0)) (y (0,1))+width (y (1,0)) (y (1,1))=1 := by
    have hn := unit_sum h.frame.ri
    rw [(ha.1 0).1,(ha.1 0).2,(ha.1 1).1,(ha.1 1).2,(ha.1 2).1,norm_zero] at hn
    unfold width
    linarith only [hn]
  have ho : ip4 (x (0,0)) (x (0,1)) (x (1,0)) (x (1,1))
      (y (0,0)) (y (0,1)) (y (1,0)) (y (1,1)) = 0 := by
    have hn := h.frame.lr
    simp [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_succ,
      (ha.1 0).1,(ha.1 0).2,(ha.1 1).1,(ha.1 1).2,(ha.1 2).1] at hn
    unfold ip4 ip2
    exact hn
  have he : ((Real.sqrt 2)⁻¹)^2=1/2 := by rw [inv_pow,Real.sq_sqrt (by norm_num)]; norm_num
  have hx : toe x ≤ tailMass x := le_add_of_nonneg_left (sq_nonneg _)
  have hy : toe x ≤ tailMass (trn x) := le_add_of_nonneg_left (sq_nonneg _)
  have ht := (spread_bounds h ha).1
  have hd := fail_reduce (X:=tailMass x) (Y:=tailMass (trn x)) (d:=offset x)
    (f:=side x) (α:=Real.sqrt (corner x*(1-4*(spread y)^2)))
    (by positivity) he ht (Real.sqrt_nonneg _) hx hξ hh rfl hu
    (spread_bounds h ha).2.2 ho (by rw [Real.sq_sqrt (corner_nonneg h)]) hg
  intro z η h₁ h₂
  exact hd.extend (sq_nonneg _) hx hy (by positivity) ht hξ
    (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) h₁ h₂

end RankTwo
end OpenQuantumProblem15
