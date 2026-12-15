module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanSelect

@[expose] public section

namespace OpenQuantumProblem15

namespace Fan

variable {X Y Z C ξ ξ' t ν μ : ℝ} {l u v w r R : ℕ}

theorem tighten (b : InBox (s*X) (s*Y) (s*Z) l u v w r R)
    (hu : u ≤ s) (hw : w ≤ s) (hd : Z ≤ X) (hk : Z ≤ Y)
    (hf : 0 ≤ 1-X-Y+Z) :
    Physical X Y Z (big l r) u (big v r) w r (small R (small u w)) ∧
    small R (small u w) ≤ u ∧ small R (small u w) ≤ w := by
  obtain ⟨⟨hl,hu'⟩,⟨hv,hw'⟩,⟨hr,hR⟩⟩ := b
  have hh := scaled_le.mp hr
  have hx := le_scaled.mp hu'
  have hy := le_scaled.mp hw'
  refine ⟨⟨?_,hx,?_,hy,hh,?_,hu,hw,hd,hk,hf⟩,val_le_iff.mp ?_,val_le_iff.mp ?_⟩
  · rw [val_big]
    exact max_le (scaled_le.mp hl) (hh.trans hd)
  · rw [val_big]
    exact max_le (scaled_le.mp hv) (hh.trans hk)
  · rw [val_small,val_small]
    exact le_min (le_scaled.mp hR) (le_min (hd.trans hx) (hk.trans hy))
  · rw [val_small,val_small]
    exact (min_le_right _ _).trans (min_le_left _ _)
  · rw [val_small,val_small]
    exact (min_le_right _ _).trans (min_le_right _ _)

structure Price (X Y Z C ξ ν : ℝ) : Prop where
  nonneg : 0 ≤ ξ
  nu_nonneg : 0 ≤ ν
  nu_le : ν ≤ (1-X)/2
  dominates : ∃ V M θ β : ℝ, 0 ≤ V ∧ 0 ≤ θ ∧ V ≤ 1-X ∧ Overlap X Y Z V M ∧ 0 ≤ M ∧
    β*(1+θ)=1 ∧ 0 ≤ β ∧ β ≤ 1 ∧
    (θ=0 ∨ C*(1+θ)=1-X-V+(β*(1-X-V)+V)*M/(C^2-(β*(1-X-V)+V)*X)) ∧
    ξ ≤ 1-X+V*θ-ν

theorem Price.actual {a t i j : ℕ}
    (b : Physical X Y Z l u v w r R) (hp : Price X Y Z C ξ ν)
    (hc : val c ≤ C) (hC : 0 < C) (hc2 : C^2=1/2)
    (h : loss l u v w r R a t i j = true) :
    ξ ≤ 1-X+val a-ν := by
  obtain ⟨_,_,_,_,hv,ht,hx,hm,hM,hβ,hb,hu,hr,he⟩ := hp.dominates
  linarith only [he,root_loss b hc hC hc2 hv ht hx hm hM hβ hb hu hr h]

end Fan
end OpenQuantumProblem15
