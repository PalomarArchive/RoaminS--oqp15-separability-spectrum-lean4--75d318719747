module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanCriterion

@[expose] public section

namespace OpenQuantumProblem15

namespace OrbitSOS

theorem strict_obstacle {X Y Z C ξ t μ f F d α x β y ν L m W a n H : ℝ}
    (o : Obstacle X Y Z C ξ t μ f F d α)
    (hc : 2*C^2=1) (ht : 0 ≤ t) (hx : Z ≤ X) (hZ : 0 ≤ Z)
    (hη : ξ ≤ 1-X+a-ν) (hn : n ≤ ν) (hz : 0 < 1-X+a-n)
    (hX : (1-X+a-n)*X < 1/2) (hB : 0 < den Z (1-X+a-n))
    (hp : 0 < 2-C*(Y-Z)/den Z (1-X+a-n)) (hl : 0 < L)
    (hr : L ≤ jointR X Y Z C F d t (1-X+a-n))
    (hy : 0 ≤ y) (hy' : y ≤ x) (hb : 0 ≤ β) (hm : 0 ≤ m) (hW : 0 < W)
    (he : (X-Z)^2*f=(2*den Z (1-X+a-n)*m*X/W)*y^2)
    (hj : (1-X+a-n)^2*(1/2+t)*m*X/(den Z (1-X+a-n)*W) ≤ β^2)
    (hs : let z := 1-X+a-n
          (α*t+β*x+cross Z d z)^2 <
            L*((1/2-X)^2-a*X+Z*((z+n)*(1/2-z*X)/den Z z)+t^2)+(L+H)*x^2)
    (hH : H ≤ β^2)
    (hA : 0 ≤ leftGap X Z t (1-X+a-ν))
    (hpay : H*y^2 ≤ toll X Z C (1-X+a-ν)*f*leftGap X Z t (1-X+a-ν))
    (hgap : let z := 1-X+a-n
      (1/2-X)^2-a*X+Z*((z+n)*(1/2-z*X)/den Z z)+t^2+x^2 ≤ leftGap X Z t (1-X+a-ν)) :
    False := by
  have he' := obstacle_bound o hc ht (hZ.trans hx) hz.le hη
    (by linarith only [hn] : 1-X+a-ν ≤ 1-X+a-n) hX hB hp hl hr hA hy hb hm hW he hj
  have ha := o.alpha_nonneg
  have hd := o.d_nonneg
  have hv : 0 ≤ cross Z d (1-X+a-n) := by unfold cross; positivity
  exact (not_lt.mpr he') (transfer_strict hl.le (by linarith only [hH]) rfl
    (add_nonneg (mul_nonneg ha ht) hv) hb hy hy' le_rfl hs hgap
    (by rw [add_sub_cancel_left]; exact hpay))

theorem gap_secant {X Z a n ν x t : ℝ} (hZ : 0 ≤ Z) (hx : Z ≤ X)
    (hn : n ≤ ν) (hη : 0 ≤ 1-X+a-ν) (hB : 0 < den Z (1-X+a-n))
    (hex : x^2=(X-Z)*ν/(2*den Z (1-X+a-n))) :
    let z := 1-X+a-n
    (1/2-X)^2-a*X+Z*((z+n)*(1/2-z*X)/den Z z)+t^2+x^2 ≤ leftGap X Z t (1-X+a-ν) := by
  let z := 1-X+a-n
  have hd : 0 < 1-2*z*Z := by unfold z; unfold den at hB; linarith
  have he := secant X Z a n ν hZ hx hn hη hd
  have hu : Z*((z+n)*(1/2-z*X)/den Z z) = (z+n)*Z*(1-2*z*X)/(1-2*z*Z) := by
    unfold den
    rw [show 1/2-z*Z=(1-2*z*Z)/2 by ring]
    field_simp
  dsimp only at he ⊢
  unfold z at hu
  rw [hu,hex,show 2*den Z (1-X+a-n)=1-2*(1-X+a-n)*Z by unfold den; ring,leftGap]
  linarith only [he]

end OrbitSOS
end OpenQuantumProblem15
