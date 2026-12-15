module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanBridge

@[expose] public section

namespace OpenQuantumProblem15

namespace OrbitSOS

theorem col_factor {w W d x m B ν μ f : ℝ} (hw : 0 < w)
    (hW : 0 < W) (hm : 0 < m) (hB : 0 < B) (hd : 0 ≤ d)
    (hf : 0 ≤ f) (hν : w*ν = W*μ) (he : d*f ≤ μ*m)
    (hx : x^2=d*ν/(2*B)) :
    ∃ y : ℝ, 0 ≤ y ∧ y^2 ≤ x^2 ∧ d^2*f=(2*B*m*w/W)*y^2 := by
  let a := d^2*f*W/(2*B*m*w)
  have ha : 0 ≤ a := by unfold a; positivity
  refine ⟨Real.sqrt a,Real.sqrt_nonneg _,?_,?_⟩
  · rw [Real.sq_sqrt ha,hx]
    unfold a
    field_simp
    linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg hd hW.le),
      congrArg (fun z => d*m*z) hν]
  · rw [Real.sq_sqrt ha]
    unfold a
    field_simp

theorem column_charge {w W r u R m B b d f y A a h H : ℝ}
    (hw : 0 < w) (hu : w ≤ u) (hr : 0 ≤ r) (hR : r ≤ R)
    (hd : d=w-R) (hd' : 0 < d) (hW : 0 < W)
    (hm : 0 ≤ m) (hb : 0 ≤ b) (hB : b ≤ B)
    (hf : 0 ≤ f) (he : d^2*f=(2*B*m*w/W)*y^2)
    (ha : 0 ≤ a) (hA : a ≤ A) (hh : 0 ≤ h) (hH : h ≤ H) :
    h*(2*b*(m*u)/(W*(u-r)^2))*a*y^2 ≤ H*f*A := by
  have hp : 0 < u-r := by linarith
  have h₁ : u*d^2 ≤ w*(u-r)^2 := by
    have hh' : w-r ≤ u-r := sub_le_sub_right hu r
    have hg : u*(w-r) ≤ w*(u-r) := by linarith only [mul_le_mul_of_nonneg_right hu hr]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd'.le
      (show d ≤ w-r by linarith) 2) (hw.le.trans hu)).trans (by
        linarith only [mul_le_mul_of_nonneg_right hg (show 0 ≤ w-r by linarith),
          mul_le_mul_of_nonneg_left hh' (mul_nonneg hw.le hp.le)])
  have h₂ : 2*b*(m*u)/(W*(u-r)^2)*y^2 ≤ f := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd')
    rw [he]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left h₁ (mul_nonneg (mul_nonneg hb hm) (sq_nonneg y)),
      mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ m*w*(u-r)^2*y^2)]
  rw [show h*(2*b*(m*u)/(W*(u-r)^2))*a*y^2=h*(2*b*(m*u)/(W*(u-r)^2)*y^2)*a by ring]
  exact mul_le_mul (mul_le_mul hH h₂ (by have := hw.trans_le hu; positivity) (hh.trans hH))
    hA ha (mul_nonneg (hh.trans hH) hf)

end OrbitSOS
end OpenQuantumProblem15
