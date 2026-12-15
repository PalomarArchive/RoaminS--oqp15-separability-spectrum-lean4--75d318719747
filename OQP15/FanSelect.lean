module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanActual
public import OQP15.FanCoverage

@[expose] public section

namespace OpenQuantumProblem15

namespace Fan

variable {l u v w r R a a' rad : ℕ} {X Y Z C ξ ξ' t ν μ : ℝ}

theorem scaled_le {x : ℝ} {a : ℕ} : (a:ℝ) ≤ s*x ↔ val a ≤ x := by
  norm_num [s,val]
  constructor <;> intro h <;> linarith

theorem le_scaled {x : ℝ} {a : ℕ} : s*x ≤ (a:ℝ) ↔ x ≤ val a := by
  norm_num [s,val]
  constructor <;> intro h <;> linarith

theorem cap_false {e : ℕ} (h : e=0 ∨ (e:ℝ)-1 < s*t) (hh : e ≠ 0 ∧ t ≤ val (e-1)) :
    False := by
  have he := le_scaled.mpr hh.2
  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hh.1),Nat.cast_one] at he
  exact not_lt.mpr he (h.resolve_left hh.1)

theorem no_cut (b : Physical X Y Z l u v w r R) (hu : R ≤ u) (hw : R ≤ w)
    (hc : 1/2 ≤ C) (hc' : C ≤ val p) (hC : val c ≤ C)
    (hξ : 0 ≤ ξ) (he : ξ ≤ 1-X+val a-ν)
    (hξ' : 0 ≤ ξ') (he' : ξ' ≤ 1-Y+val a'-μ)
    (hm : 0 ≤ μ) (hcpl : X*ν=Y*μ)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hf : Blocked X Y Z C ξ t)
    (hf' : Blocked Y X Z C ξ' t)
    (h : Active l u v w r R a a' rad (s*ν) (s*t)) :
    ∃ n N tl T A B : ℕ, val n ≤ ν ∧ ν ≤ val N ∧ val tl ≤ t ∧ t ≤ val T ∧ 0 < rad ∧
      quadratic l u v w r R a rad n N tl T A B = true := by
  rcases h with ⟨n,j,e,hn,hc₁,he₁|⟨hw',_,he₁⟩⟩|⟨n,N,tl,T,A,B,h₁,h₂,h₃⟩
  · have hh := scaled_le.mp hn
    exact (cap_false hc₁ (actual_metric b hu hc hc' hC hξ (by linarith) ht ht' hf he₁)).elim
  · have hh := val_lower_mul b.hl (scaled_le.mp hn)
    have hν : val (lo (dn l n) w) ≤ μ := by
      refine (val_lo _ _ hw').trans ((div_le_iff₀ (val_pos hw')).mpr ?_)
      linarith only [hh,hcpl,mul_le_mul_of_nonneg_right b.hw hm]
    exact (cap_false hc₁ (actual_metric b.swapped hw hc hc' hC hξ' (by linarith) ht ht' hf' he₁)).elim
  · exact ⟨n,N,tl,T,A,B,scaled_le.mp h₁.1,le_scaled.mp h₁.2,scaled_le.mp h₂.1,
      le_scaled.mp h₂.2,h₃⟩

end Fan
end OpenQuantumProblem15
