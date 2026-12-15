module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanCriterion
public import OQP15.OrbitActual
public import OQP15.FanFactor

@[expose] public section

namespace OpenQuantumProblem15

namespace OrbitSOS

theorem weak_contact {X Y Z C ξ t μ f F d α x β y ν L K m W μ₁ : ℝ}
    (o : Obstacle X Y Z C ξ t μ f F d α)
    (hc : 2*C^2=1) (hC : 0 ≤ C) (ht : 0 ≤ t) (hx : Z ≤ X) (hz : 0 < 1-X)
    (hξ : 0 ≤ ξ) (hη : ξ ≤ 1-X-μ₁) (hX : (1-X)*X < 1/2) (hB : 0 < den Z (1-X))
    (hp : 0 < 2-C*(Y-Z)/den Z (1-X)) (hl : 0 < L)
    (hr : L ≤ jointR X Y Z C F d t (1-X))
    (hy : 0 ≤ y) (hy' : y ≤ x) (hb : 0 ≤ β) (hm : 0 ≤ m) (hW : 0 < W)
    (he : (X-Z)^2*f=(2*den Z (1-X)*m*X/W)*y^2)
    (hj : (1-X)^2*(1/2+t)*m*X/(den Z (1-X)*W) ≤ β^2)
    (hs : α^2+β^2+K < L) (hk : 0 ≤ K)
    (hv : (cross Z d (1-X))^2 ≤ K*(Z*((1-X)*(1/2-(1-X)*X)/den Z (1-X))))
    (hZ : 0 ≤ Z) (hY : 0 < Y) (hν : 0 ≤ ν) (hμ : 0 ≤ μ)
    (hν' : ν ≤ μ₁) (heq : X*ν=Y*μ) (hex : x^2=(X-Z)*ν/(2*den Z (1-X))) :
    X=1/2 ∧ μ₁=0 ∧ μ=0 ∧ t=0 ∧ Z=0 := by
  let G := Z*((1-X)*(1/2-(1-X)*X)/den Z (1-X))
  have hg : 0 < (1-X)*(1/2-(1-X)*X)/den Z (1-X) :=
    div_pos (mul_pos hz (sub_pos.mpr hX)) hB
  have hg' := mul_nonneg hZ hg.le
  have hw := hZ.trans hx
  have hd : 0 < 1-2*(1-X)*Z := by unfold den at hB; linarith
  have ha := physical_deficit ξ X μ₁ ν Z hξ hη hν' hν hZ hx hd
  have hA : t^2+x^2+G+(1/2-X)^2 ≤ leftGap X Z t ξ := by
    have hu : G = (1-X)*Z*(1-2*(1-X)*X)/(1-2*(1-X)*Z) := by
      unfold G den
      rw [show 1/2-(1-X)*Z=(1-2*(1-X)*Z)/2 by ring]
      field_simp
    rw [hex,show 2*den Z (1-X)=1-2*(1-X)*Z by unfold den; ring,hu,leftGap]
    linarith only [ha]
  have hA' : 0 ≤ leftGap X Z t ξ :=
    le_trans (add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) hg') (sq_nonneg _)) hA
  have hu := obstacle_bound o hc ht hw hz.le le_rfl (show ξ ≤ 1-X by linarith)
    hX hB hp hl hr hA' hy hb hm hW he hj
  have hq : 0 < den Z ξ := by
    unfold den at hB ⊢
    linarith only [hB,mul_le_mul_of_nonneg_right (show ξ ≤ 1-X by linarith) hZ]
  have hr' : L ≤ L+toll X Z C ξ*f :=
    le_add_of_nonneg_right (mul_nonneg
      (div_nonneg (mul_nonneg (mul_nonneg hC hξ) (sub_nonneg.mpr hx)) hq.le) o.col_nonneg)
  rw [mul_comm (L+toll X Z C ξ*f)] at hu
  refine touching α β (cross Z d (1-X)) t x G K L ((1/2-X)^2) _ _ _ X Y Z μ₁ μ ξ
    hs hk hg' hv le_rfl hA hZ (fun h => mul_pos h hg) hY (hν.trans hν') hμ ?_ hη ?_ hr' ?_ hu
  · rw [← heq]
    exact mul_le_mul_of_nonneg_left hν' hw
  · intro h
    simp [leftGap,h]
  · have hh := o.alpha_nonneg
    have hd' := o.d_nonneg
    have hv' : 0 ≤ cross Z d (1-X) := by unfold cross; positivity
    exact pow_le_pow_left₀ (by positivity)
      (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hy' hb)) le_rfl) 2

end OrbitSOS
end OpenQuantumProblem15
