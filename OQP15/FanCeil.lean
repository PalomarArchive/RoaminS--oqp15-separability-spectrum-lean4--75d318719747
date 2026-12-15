module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanBridge

@[expose] public section

namespace OpenQuantumProblem15

namespace Fan

def ceiling (l u a n : ℕ) : ℕ :=
  let Z := s-u+a-n
  let z := s-l+a-n
  let zw₀ := near l u + up a u - dn n l
  let zw₁ := bif Nat.ble (2*u) (s+a-n) then small zw₀ (up u Z) else zw₀
  bif Nat.ble (s+a-n) (2*l) then small zw₁ (up l z) else zw₁

def cubic (l u a n : ℕ) : ℕ :=
  let z := s-l+a-n
  bif Nat.ble (s+a-n) (3*l) then up (sq z) l else up z (ceiling l u a n)

variable {l u v w r R a n : ℕ} {X Y Z : ℝ}

theorem left_price {k : ℕ} (hk : k ≤ s) (hn : 0 < s-k+a-n) :
    val (s-k+a-n) = 1-val k+val a-val n := by
  rw [val_sub (show n ≤ s-k+a by omega),val_add,val_sub hk,val_unit]

theorem y_bounds (b : Physical X Y Z l u v w r R) (hn : 0 < s-u+a-n) :
    let z := 1-X+val a-val n
    0 < z ∧ val (s-u+a-n) ≤ z ∧ z ≤ val (s-l+a-n) ∧
    val (small (dn l (s-l+a-n)) (dn u (s-u+a-n))) ≤ X*z ∧
    z*X ≤ val (ceiling l u a n) := by
  have hlu := val_le_iff.mp (b.hl.trans b.hu)
  have hn' : 0 < s-l+a-n := by omega
  have hs : n ≤ s+a := by omega
  have hu := left_price b.cap hn
  have hl := left_price (hlu.trans b.cap) hn'
  have he : val (s+a-n) = 1+val a-val n := by rw [val_sub hs,val_add,val_unit]
  have h : val (s-u+a-n) ≤ 1-X+val a-val n := by linarith only [hu,b.hu]
  refine ⟨(val_pos hn).trans_le h,h,b.budget le_rfl,?_,?_⟩
  · rw [val_small]
    have h₁ := val_dn l (s-l+a-n)
    have h₂ := val_dn u (s-u+a-n)
    rw [hl] at h₁
    rw [hu] at h₂
    rcases le_total (val l+X) (1+val a-val n) with hh|hh
    · exact (min_le_left _ _).trans (by
        linarith only [h₁,mul_nonneg (sub_nonneg.mpr b.hl) (sub_nonneg.mpr hh)])
    · exact (min_le_right _ _).trans (by
        linarith only [h₂,mul_nonneg (sub_nonneg.mpr b.hu)
          (show 0 ≤ val u+X-(1+val a-val n) by linarith [b.hu,b.hl])])
  · have h₁ := b.joint (le_refl (1-X+val a-val n))
    have step {M i j : ℕ} (hM : (1-X+val a-val n)*X ≤ val M)
        (hp : i ≤ j → (1-X+val a-val n)*X ≤ val (up u (s-u+a-n))) :
        (1-X+val a-val n)*X ≤ val (bif Nat.ble i j then small M (up u (s-u+a-n)) else M) := by
      cases h' : Nat.ble i j
      · exact hM
      · rw [Bool.cond_true,val_small]
        exact le_min hM (hp (Nat.ble_eq.mp h'))
    have hh := step (i:=2*u) (j:=s+a-n) h₁ (by
      intro hx
      have hy := val_mono hx
      rw [val_double,he] at hy
      refine le_trans ?_ (val_up _ _)
      rw [hu]
      linarith only [mul_nonneg (sub_nonneg.mpr b.hu)
        (show 0 ≤ 1+val a-val n-(X+val u) by linarith [b.hu,b.hl])])
    unfold ceiling
    cases h' : Nat.ble (s+a-n) (2*l)
    · exact hh
    · rw [Bool.cond_true,val_small]
      apply le_min hh
      have hy := val_mono (Nat.ble_eq.mp h')
      rw [he,val_double] at hy
      refine le_trans ?_ (val_up _ _)
      rw [hl]
      linarith only [mul_nonneg (sub_nonneg.mpr b.hl)
        (show 0 ≤ val l+X-(1+val a-val n) by linarith [b.hl])]

end Fan
end OpenQuantumProblem15
