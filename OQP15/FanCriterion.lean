module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanCharge

@[expose] public section

namespace OpenQuantumProblem15

namespace OrbitSOS

noncomputable def den (Z z : ℝ) := 1/2-z*Z
noncomputable def toll (X Z C z : ℝ) := C*z*(X-Z)/den Z z
noncomputable def leftGap (X Z t z : ℝ) := 1/4-z*(X-Z)/(1-2*z*Z)+t^2
noncomputable def cross (Z d z : ℝ) := 859/1000*(z*d/den Z z)
noncomputable def jointR (X Y Z C F d t z : ℝ) :=
  lowerR C (toll X Z C z) (den Z z) (Y-Z) F (z*d/den Z z) t

structure Obstacle (X Y Z C ξ t μ f F d α : ℝ) : Prop where
  col_nonneg : 0 ≤ f
  col_budget : (X-Z)*f ≤ μ*(1-Y-μ)
  mass : F^2=1-X-(Y-Z)
  radical : d^2=(X-Z)*Z*(Y-Z)
  d_nonneg : 0 ≤ d
  F_nonneg : 0 ≤ F
  alpha_nonneg : 0 ≤ α
  alpha : α^2 ≤ (1-X-Y+Z)*(1-4*t^2)
  compare : ∀ z η : ℝ, ξ ≤ η → η ≤ z → z*X < 1/2 → 0 < den Z z →
    0 < 2-C*(Y-Z)/den Z z → 0 < jointR X Y Z C F d t z →
    0 ≤ leftGap X Z t η →
    (jointR X Y Z C F d t z+toll X Z C η*f)*leftGap X Z t η ≤
      (α*t+Real.sqrt ((toll X Z C z)^2*f*(1/2+t))+cross Z d z)^2

theorem obstacle_bound {X Y Z C ξ t μ f F d α z η y β m W L : ℝ}
    (o : Obstacle X Y Z C ξ t μ f F d α)
    (hc : 2*C^2=1) (ht : 0 ≤ t) (hx : 0 ≤ X) (hz : 0 ≤ z)
    (hξ : ξ ≤ η) (hη : η ≤ z) (hX : z*X < 1/2) (hB : 0 < den Z z)
    (hp : 0 < 2-C*(Y-Z)/den Z z) (hl : 0 < L)
    (hr : L ≤ jointR X Y Z C F d t z) (hA : 0 ≤ leftGap X Z t η)
    (hy : 0 ≤ y) (hb : 0 ≤ β) (hm : 0 ≤ m) (hW : 0 < W)
    (he : (X-Z)^2*f=(2*den Z z*m*X/W)*y^2)
    (hj : z^2*(1/2+t)*m*X/(den Z z*W) ≤ β^2) :
    (L+toll X Z C η*f)*leftGap X Z t η ≤ (α*t+β*y+cross Z d z)^2 := by
  have hh := col_test hc hW hB hz le_rfl hx hm ht
    (show toll X Z C z=C*z*(X-Z)/den Z z by rfl) he
    (e:=Real.sqrt ((toll X Z C z)^2*f*(1/2+t))) (Real.sq_sqrt
      (mul_nonneg (mul_nonneg (sq_nonneg _) o.col_nonneg) (by linarith))).le hj
  have hs : Real.sqrt ((toll X Z C z)^2*f*(1/2+t)) ≤ β*y :=
    le_of_sq_le_sq (by rw [mul_pow]; exact hh) (mul_nonneg hb hy)
  apply le_trans (mul_le_mul_of_nonneg_right (add_le_add hr le_rfl) hA)
  apply le_trans (o.compare z η hξ hη hX hB hp (hl.trans_le hr) hA)
  have ha := o.alpha_nonneg
  have hd := o.d_nonneg
  have hv : 0 ≤ cross Z d z := by unfold cross; positivity
  exact pow_le_pow_left₀ (by positivity) (add_le_add (add_le_add le_rfl hs) le_rfl) 2

end OrbitSOS
end OpenQuantumProblem15
