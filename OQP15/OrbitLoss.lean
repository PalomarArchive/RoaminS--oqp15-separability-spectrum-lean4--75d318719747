module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.OrbitSOS

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitSOS

theorem affine_enclosure {K L N J x e X Y : ℝ} (hL : 0 < L)
    (hx : 0 ≤ x) (hK : L*x ≤ K) (hN : X^2 ≤ N) (hT : Y^2 ≤ N-J*K/L)
    (hD : 0 < N-J*x) (he : e*(N-J*x) ≤ x*(K-L*x)) :
    e*(L*(X+Y)^2) ≤ K^2 := by
  have hk := (mul_nonneg hL.le hx).trans hK
  have ht : Y^2*L ≤ N*L-J*K := by
    have hh := (div_le_iff₀ hL).mp (show J*K/L ≤ N-Y^2 by linarith)
    linarith
  apply le_of_mul_le_mul_right _ hD
  linarith only [sq_nonneg (X*(K-L*x)-Y*L*x),
    mul_le_mul_of_nonneg_right he (mul_nonneg hL.le (sq_nonneg (X+Y))),
    mul_le_mul_of_nonneg_left hN (mul_nonneg hk (sub_nonneg.mpr hK)),
    mul_le_mul_of_nonneg_left ht (mul_nonneg hk hx)]

theorem beta_estimate {C q w u v θ β γ m : ℝ}
    (hC : 0 < C) (hθ : 0 ≤ θ) (hm : 0 ≤ m) (hg : 0 ≤ γ)
    (hβ : β*(1+θ)=1) (hs : q=u+v) (he : γ=β*u+v)
    (hR : 0 < C^2-q*w) (hd : 0 < C^2-γ*w)
    (hguard : C^2 ≤ β*u*(C+w)+v*w)
    (hroot : C*(1+θ)=u+γ*m/(C^2-γ*w)) :
    0 ≤ q-C*θ ∧ C*(1+θ) ≤ u+(q-C*θ)*m/(C^2-q*w) := by
  have h : γ*(C^2-q*w) ≤ (q-C*θ)*(C^2-γ*w) := by
    rw [hs,he]
    linear_combination C*θ*hguard + C^2*u*hβ
  refine ⟨nonneg_of_mul_nonneg_left ((mul_nonneg hg hR.le).trans h) hd,?_⟩
  rw [hroot]
  apply add_le_add le_rfl
  rw [div_le_div_iff₀ hd hR]
  linarith only [mul_le_mul_of_nonneg_right h hm]

theorem loss_line {C q R v θ m M B : ℝ}
    (hC : 0 < C) (hR : 0 < R) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hv : 0 ≤ v) (hθ : 0 ≤ θ) (hq : 0 ≤ q-C*θ)
    (hm : m+B*v ≤ M) (hr : C*(1+θ) ≤ q-v+(q-C*θ)*m/R) :
    let K := q+q*(M/R)-C
    let L := C*(1+M/R)
    let N := 1+B*q/R
    let J := C*B/R
    0 < L ∧ L*θ ≤ K ∧ 0 < N-J*θ ∧ N-J*K/L=1+B*C/(R+M) ∧
      (v*θ)*(N-J*θ) ≤ θ*(K-L*θ) := by
  intro K L N J
  have hl : 0 < L := by unfold L; positivity
  have hd : 0 < N-J*θ := by
    have hh : N-J*θ = 1+B*(q-C*θ)/R := by unfold N J; ring
    rw [hh]
    positivity
  have he : v*(N-J*θ) ≤ K-L*θ := by
    unfold K L N J
    field_simp at hr ⊢
    linarith only [hr,mul_le_mul_of_nonneg_left hm hq]
  refine ⟨hl,sub_nonneg.mp ((mul_nonneg hv hd.le).trans he),hd,?_,?_⟩
  · have hh : J*K/L=N-(1+B*C/(R+M)) := by
      rw [div_eq_iff hl.ne']
      unfold K L N J
      field_simp
      ring
    rw [hh,sub_sub_cancel]
  · linarith only [mul_le_mul_of_nonneg_left he hθ]

end OrbitSOS
end OpenQuantumProblem15
