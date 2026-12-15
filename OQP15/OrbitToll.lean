module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.OrbitGram
public import OQP15.RankTwoPhase

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace OrbitWeight
open RankTwo OrbitSOS

theorem partsX (x : V) : tailMass x-toe x=‖x (2,0)‖^2 := add_sub_cancel_right _ _
theorem partsY (x : V) : tailMass (trn x)-toe x=‖x (0,2)‖^2 := add_sub_cancel_right _ _

theorem times_k (x : V) (η s : ℝ) :
    C₀*K x C₀ (η/C₀) s=C₀*(C₀-s)-η*toe x := by
  have hc := pos
  unfold K
  field_simp

theorem bottom_k (x : V) (η : ℝ) :
    C₀*K x C₀ (η/C₀) 0=den (toe x) η := by
  rw [times_k,sub_zero,← sq,half,den]

theorem times_h (x : V) (η s : ℝ) (hk : 0 < K x C₀ (η/C₀) s) :
    H x C₀ (η/C₀) s*(C₀*K x C₀ (η/C₀) s)=η*(tailMass x-toe x)*(C₀-s) := by
  rw [H,axisLoss,norm_mul,norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,mul_pow,sq_abs,partsX]
  have hc := pos
  rw [add_mul,← mul_assoc (_ / K x C₀ (η/C₀) s) C₀, mul_comm (_ / K x C₀ (η/C₀) s) C₀,
    mul_assoc C₀ (_ / K x C₀ (η/C₀) s),div_mul_cancel₀ _ hk.ne']
  unfold K toe
  field_simp
  ring

variable {x y : V} {η : ℝ}

theorem gram_parameters (hx : η*tailMass x < 1/2) (hb : 0 < den (toe x) η) :
    Valid x C₀ (η/C₀) 0 0 ∧ H x C₀ (η/C₀) 0=toll (tailMass x) (toe x) C₀ η := by
  have hk : 0 < K x C₀ (η/C₀) 0 :=
    pos_of_mul_pos_right (by rw [bottom_k]; exact hb) pos.le
  have hh := times_h x η 0 hk
  rw [bottom_k,sub_zero] at hh
  refine ⟨⟨hk,by simpa using pos,?_⟩, (eq_div_iff hb.ne').mpr (by rw [hh]; ring)⟩
  rw [sub_zero]
  apply lt_of_mul_lt_mul_right _ hb.le
  rw [hh,den]
  linarith only [mul_lt_mul_of_pos_right hx pos]

theorem slip_norm (he : 0 ≤ η) (hb : 0 < den (toe x) η) :
    ‖slip x C₀ (η/C₀) 0‖=η*offset x/den (toe x) η := by
  have hk : 0 < K x C₀ (η/C₀) 0 :=
    pos_of_mul_pos_right (by rw [bottom_k]; exact hb) pos.le
  have hc := pos
  have ho : offset x=‖x (2,0)‖*‖x (2,2)‖*‖x (0,2)‖ := by
    rw [offset,partsX,partsY,toe,← mul_pow,← mul_pow,Real.sqrt_sq (by positivity)]
  rw [slip,drift,axisLoss,norm_mul,norm_div,norm_mul,norm_mul,norm_star,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg he hc.le),abs_of_pos hk,ho,← bottom_k]
  field_simp

theorem gram_gap (h : Contact x y) (ha : Aligned x y)
    (hb : 0 < den (toe x) η) (hh : H x C₀ (η/C₀) 0=toll (tailMass x) (toe x) C₀ η) :
    remY x y C₀ (η/C₀)=leftGap (tailMass x) (toe x) (spread y) η := by
  have hg : C₀*H x C₀ (η/C₀) 0=η*(tailMass x-toe x)/(1-2*η*toe x) := by
    rw [hh,toll,← mul_div_assoc,show 1-2*η*toe x=2*den (toe x) η by unfold den; ring]
    field_simp
    linear_combination 2*η*(tailMass x-toe x)*half
  unfold remY margin detY determinant ySum leftGap
  have hs := (spread_bounds h ha).2.2
  unfold area at hs ⊢
  linarith only [hg,half,hs]

theorem obstruction (h : Contact x y) (ha : Aligned x y)
    {ξ : ℝ} (hξ : 0 ≤ ξ) (hf : Stuck x y (ξ/C₀)) :
    GramObstruction x y ξ := by
  intro η he hu hb
  obtain ⟨hv,hh⟩ := gram_parameters hu hb
  have hi := hf.mono (div_le_div_of_nonneg_right he pos.le)
  refine ⟨slip x C₀ (η/C₀) 0,slip_norm (hξ.trans he) hb,?_⟩
  have hl := gram_limit h ha hi hv
  rw [gram_gap h ha hb hh] at hl
  have hr : ‖x (0,2)‖^2/K x C₀ (η/C₀) 0=
      C₀*(tailMass (trn x)-toe x)/den (toe x) η := by
    rw [partsY,← bottom_k,mul_div_mul_left _ _ pos.ne']
  unfold remX remXY at hl
  rw [hh,hr] at hl
  exact fun hp _ => hl hp

end OrbitWeight
end OpenQuantumProblem15
