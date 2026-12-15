module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanCriterion

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitSOS

variable {X Y Z C ξ η z d F α f t : ℝ}

theorem proxy {Q : ℝ} (hz : 0 ≤ Z) (he : 0 ≤ η) (h : η ≤ z)
    (hb : 0 < den Z z) (hq : 0 ≤ Q) :
    η*Q/den Z η ≤ z*Q/den Z z := by
  have hh : den Z z ≤ den Z η := by unfold den; linarith [mul_le_mul_of_nonneg_right h hz]
  exact div_le_div₀ (mul_nonneg (he.trans h) hq) (mul_le_mul_of_nonneg_right h hq) hb hh

theorem toll_proxy (hz : 0 ≤ Z) (hx : Z ≤ X) (hc : 0 ≤ C)
    (he : 0 ≤ η) (h : η ≤ z) (hb : 0 < den Z z) :
    toll X Z C η ≤ toll X Z C z := by
  unfold toll
  rw [mul_assoc,mul_assoc C, mul_div_assoc,mul_div_assoc C]
  exact mul_le_mul_of_nonneg_left (proxy hz he h hb (sub_nonneg.mpr hx)) hc

theorem lower_proxy {h H B b k a A : ℝ} (hc : 0 ≤ C) (ht : 0 ≤ t)
    (hk : 0 ≤ k) (hf : 0 ≤ F) (ha : 0 ≤ a) (hh : h ≤ H) (hd : a ≤ A)
    (hb : 0 < b) (he : b ≤ B)
    (hp : 0 < 2-C*k/b) (hl : 0 < lowerR C H b k F A t) :
    lowerR C H b k F A t ≤ lowerR C h B k F a t := by
  unfold lowerR at hl ⊢
  have hg : 0 < (C+1/2-H)*(C+1/2)-H*t-t^2 :=
    pos_of_mul_pos_left (by
      linarith only [hl,mul_nonneg (by positivity : 0 ≤ C+1/2+t) (sq_nonneg (F+A))]) hp.le
  apply sub_le_sub
  · refine mul_le_mul ?_ ?_ hp.le ?_
    · nlinarith only [hh,mul_le_mul_of_nonneg_right hh hc,mul_le_mul_of_nonneg_right hh ht]
    · exact sub_le_sub_left (div_le_div_of_nonneg_left (mul_nonneg hc hk) hb he) _
    · linarith only [hg,hh,mul_le_mul_of_nonneg_right hh hc,mul_le_mul_of_nonneg_right hh ht]
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg hf ha)
      (add_le_add le_rfl hd) 2) (by positivity)

def FailedGram (X Y Z C ξ t f F d α : ℝ) : Prop :=
  ∀ η : ℝ, ξ ≤ η → η*X < 1/2 → 0 < den Z η →
    0 < 2-C*(Y-Z)/den Z η → 0 < jointR X Y Z C F d t η →
    0 ≤ leftGap X Z t η →
    (jointR X Y Z C F d t η+toll X Z C η*f)*leftGap X Z t η ≤
      (α*t+Real.sqrt ((toll X Z C η)^2*f*(1/2+t))+cross Z d η)^2

theorem FailedGram.extend (m : FailedGram X Y Z C ξ t f F d α)
    (hz : 0 ≤ Z) (hx : Z ≤ X) (hy : Z ≤ Y) (hc : 0 ≤ C) (ht : 0 ≤ t)
    (hξ : 0 ≤ ξ) (hf : 0 ≤ f) (hF : 0 ≤ F) (hd : 0 ≤ d) (ha : 0 ≤ α)
    (he : ξ ≤ η) (h : η ≤ z) (hu : z*X < 1/2) (hb : 0 < den Z z)
    (hp : 0 < 2-C*(Y-Z)/den Z z) (hl : 0 < jointR X Y Z C F d t z)
    (hg : 0 ≤ leftGap X Z t η) :
    (jointR X Y Z C F d t z+toll X Z C η*f)*leftGap X Z t η ≤
      (α*t+Real.sqrt ((toll X Z C z)^2*f*(1/2+t))+cross Z d z)^2 := by
  have hη := hξ.trans he
  have hh : den Z z ≤ den Z η := by unfold den; linarith [mul_le_mul_of_nonneg_right h hz]
  have hB := hb.trans_le hh
  have hT := toll_proxy hz hx hc hη h hb
  have hD := proxy hz hη h hb hd
  have hr : jointR X Y Z C F d t z ≤ jointR X Y Z C F d t η :=
    lower_proxy hc ht (sub_nonneg.mpr hy) hF (by positivity) hT hD hb hh hp hl
  have hh' : 0 < 2-C*(Y-Z)/den Z η :=
    hp.trans_le (sub_le_sub_left
      (div_le_div_of_nonneg_left (mul_nonneg hc (sub_nonneg.mpr hy)) hb hh) _)
  have he' := m η he ((mul_le_mul_of_nonneg_right h (hz.trans hx)).trans_lt hu)
    hB hh' (hl.trans_le hr) hg
  apply le_trans (mul_le_mul_of_nonneg_right (add_le_add hr le_rfl) hg)
  apply le_trans he'
  have hn : 0 ≤ toll X Z C η :=
    div_nonneg (mul_nonneg (mul_nonneg hc hη) (sub_nonneg.mpr hx)) hB.le
  have hv : 0 ≤ cross Z d η := by unfold cross; positivity
  apply pow_le_pow_left₀ (by positivity)
  refine add_le_add (add_le_add le_rfl (Real.sqrt_le_sqrt ?_))
    (mul_le_mul_of_nonneg_left hD (by norm_num : (0:ℝ) ≤ 859/1000))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hT 2) hf) (by positivity)

end OrbitSOS
end OpenQuantumProblem15
