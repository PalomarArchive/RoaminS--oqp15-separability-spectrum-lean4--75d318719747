module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanBridge

@[expose] public section

namespace OpenQuantumProblem15

namespace OrbitSOS

theorem col_zero {d f : ℝ} (hd : 0 < d) (hf : 0 ≤ f) (he : d*f ≤ 0) : f=0 :=
  le_antisymm (nonpos_of_mul_nonpos_right he hd) hf

theorem transfer_strict {R U J A D H f a b v t x y τ : ℝ}
    (hr : 0 ≤ R) (hu : U-R ≤ J) (hb : b^2=J)
    (ha : 0 ≤ a*t+v) (hb' : 0 ≤ b) (hy : 0 ≤ y) (hx : y ≤ x)
    (ht : τ^2 ≤ (a*t+b*y+v)^2)
    (he : (a*t+b*x+v)^2 < R*D+U*x^2)
    (hd : D+x^2 ≤ A) (hc : (U-R)*y^2 ≤ H*f*A) :
    τ^2 < (R+H*f)*A := by
  have hh := column (a*t+v) b x y (U-R) ha hb' hy hx (by rwa [hb])
  linarith only [ht,hh,he,mul_le_mul_of_nonneg_left hd hr,hc]

theorem col_test {C ξ w d f m W B z t h e y J : ℝ}
    (hc : 2*C^2=1) (hW : 0 < W) (hB : 0 < B) (hz : 0 ≤ ξ) (hu : ξ ≤ z)
    (hw : 0 ≤ w) (hm : 0 ≤ m) (ht : 0 ≤ t)
    (he : h=C*ξ*d/B) (hf : d^2*f=(2*B*m*w/W)*y^2)
    (he' : e^2 ≤ h^2*f*(1/2+t)) (hj : z^2*(1/2+t)*m*w/(B*W) ≤ J) :
    e^2 ≤ J*y^2 := by
  refine he'.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hj (sq_nonneg _)))
  rw [he,div_pow,mul_pow,mul_pow]
  have h₁ : C^2*ξ^2*d^2/B^2*f*(1/2+t)=ξ^2*(1/2+t)*m*w/(B*W)*y^2 := by
    rw [show C^2*ξ^2*d^2/B^2*f*(1/2+t)=(C^2*ξ^2/B^2)*(d^2*f)*(1/2+t) by ring,hf]
    rw [show C^2=1/2 by linarith only [hc]]
    field_simp
  rw [h₁]
  gcongr

end OrbitSOS
end OpenQuantumProblem15
