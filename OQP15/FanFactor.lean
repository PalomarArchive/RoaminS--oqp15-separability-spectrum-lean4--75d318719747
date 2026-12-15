module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanCharge

@[expose] public section

namespace OpenQuantumProblem15

namespace OrbitSOS

theorem col_reduced {w W d x m B ν μ f : ℝ} (hw : 0 < w)
    (hW : 0 < W) (hm : 0 ≤ m) (hB : 0 < B) (hd : 0 < d)
    (hf : 0 ≤ f) (hν : w*ν = W*μ) (he : d*f ≤ μ*m)
    (hx : x^2=d*ν/(2*B)) (hx' : 0 ≤ x) :
    ∃ y : ℝ, 0 ≤ y ∧ y ≤ x ∧ d^2*f=(2*B*m*w/W)*y^2 := by
  rcases hm.eq_or_lt with h|h
  · rw [← h,mul_zero] at he
    rw [col_zero hd hf he]
    exact ⟨0,le_rfl,hx',by ring⟩
  obtain ⟨y,hy,h₁,h₂⟩ := col_factor hw hW h hB hd.le hf hν he hx
  exact ⟨y,hy,le_of_sq_le_sq h₁ hx',h₂⟩

theorem mixed_eta {w W d x m B ν μ f V : ℝ} (hw : 0 < w)
    (hv : 0 < V) (hw' : V ≤ W) (hm : 0 ≤ m)
    (hB : 0 < B) (hd : 0 < d) (hf : 0 ≤ f)
    (hν : w*ν=W*μ) (hmu : 0 ≤ μ)
    (he : d*f ≤ μ*(1-W-μ)) (hu : 1-W-μ ≤ m)
    (hx : x^2=d*ν/(2*B)) (hx' : 0 ≤ x) :
    ∃ y : ℝ, 0 ≤ y ∧ y ≤ x ∧ d^2*f=(2*B*m*w/V)*y^2 := by
  have hh : μ ≤ w*ν/V := by
    rw [le_div_iff₀ hv,hν,mul_comm μ]
    exact mul_le_mul_of_nonneg_right hw' hmu
  exact col_reduced hw hv hm hB hd hf (mul_div_cancel₀ _ hv.ne').symm
    (he.trans ((mul_le_mul_of_nonneg_left hu hmu).trans (mul_le_mul_of_nonneg_right hh hm))) hx hx'

end OrbitSOS
end OpenQuantumProblem15
