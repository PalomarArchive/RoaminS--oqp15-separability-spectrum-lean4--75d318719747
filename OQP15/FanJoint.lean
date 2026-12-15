module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanGain

@[expose] public section

namespace OpenQuantumProblem15

namespace OrbitSOS

noncomputable def joint (C w z r k D t : ℝ) :=
  C+w/2-t-2*C*(z*w)-(w-2*t)*(z*r)+(C*(t-1/2)+z*w-2*z*r)*k-2*z*D

noncomputable def lowerR (C h B k f δ t : ℝ) :=
  ((C+1/2-h)*(C+1/2)-h*t-t^2)*(2-C*k/B)-(C+1/2+t)*(f+δ)^2

theorem joint_identity {C w z r k F d B : ℝ} (hc : 2*C^2=1)
    (hf : F^2=1-w-k) (hd : d^2=(w-r)*r*k)
    (he : B=1/2-z*r) (hb : 0 < B) (t : ℝ) :
    lowerR C (C*z*(w-r)/B) B k F (z*d/B) t =
      (C+1/2+t)*(joint C w z r k (d*F) t/B) := by
  have hc' : C^2=1/2 := by linarith
  have hh : (C+1/2-t-C*z*(w-r)/B)*(2-C*k/B)-(F+z*d/B)^2 =
      joint C w z r k (d*F) t/B := by
    apply (eq_div_iff hb.ne').mpr
    have hg : (C*z*(w-r)/B)*(C*k/B)-(z*d/B)^2=z*(w-r)*k/B := by
      field_simp
      rw [hd,he]
      linear_combination z*(w-r)*k*hc'
    unfold joint
    have h₁ : B*(C*k/B)=C*k := mul_div_cancel₀ _ hb.ne'
    have h₂ : B*(C*z*(w-r)/B)=C*z*(w-r) := mul_div_cancel₀ _ hb.ne'
    have h₃ : B*(z*d/B)=z*d := mul_div_cancel₀ _ hb.ne'
    have h₄ : B*(z*(w-r)*k/B)=z*(w-r)*k := mul_div_cancel₀ _ hb.ne'
    have hu := congrArg (fun x => B*x) hg
    rw [h₄] at hu
    linarith only [hu,h₂,congrArg (fun x => (C+1/2-t)*x) h₁,
      congrArg (fun x => 2*F*x) h₃,congrArg (fun x => B*x) hf,
      congrArg (fun x => (2*C-2*t+w+k)*x) he,congrArg (fun x => k*x) hc']
  rw [← hh,lowerR]
  ring

theorem joint_concave {C h B k F δ t l u M : ℝ}
    (hp : 0 ≤ 2-C*k/B) (hl : l ≤ t) (hu : t ≤ u)
    (hx : M ≤ lowerR C h B k F δ l) (hy : M ≤ lowerR C h B k F δ u) :
    M ≤ lowerR C h B k F δ t := by
  rcases hl.eq_or_lt with he|h'
  · rwa [← he]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (h'.trans_le hu))
  unfold lowerR at *
  linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hl),
    mul_nonneg hp (mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl))
      (sub_nonneg.mpr (hl.trans hu)))]

end OrbitSOS
end OpenQuantumProblem15
