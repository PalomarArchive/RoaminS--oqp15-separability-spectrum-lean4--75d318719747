module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanTerminal
public import OQP15.FanCore

@[expose] public section

namespace OpenQuantumProblem15

namespace Fan
open OrbitSOS

variable {X Y Z C ξ ξ' t ν μ μ₁ : ℝ}

theorem full_terminal (hzx : Z ≤ X) (hzy : Z ≤ Y) (hd : X+Y ≤ 1+Z)
    (hc : 0 < C) (hc2 : C^2=1/2)
    (hν : 0 ≤ ν) (hν' : ν ≤ μ₁) (hp : Price X Y Z C ξ μ₁) (hp' : Price Y X Z C ξ' μ)
    (hcpl : X*ν=Y*μ) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hf : Blocked X Y Z C ξ t) (hf' : Blocked Y X Z C ξ' t) :
    Outside (s*X) (s*Y) (s*Z) → Terminal X Y Z ξ ξ' ν μ μ₁ t := by
  rintro ⟨l,u,v,w,r,R,k,a,b,i,j,a',b',i',j',d,h,hu,hw,_,hh⟩

  have hC : val c ≤ C := by norm_num [val,c]; nlinarith
  have hC' : C ≤ val p := by norm_num [val,p]; nlinarith
  obtain ⟨box,hl,hr⟩ := tighten h hu hw hzx hzy (by linarith)
  simp only [checked,Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,Nat.ble_eq] at hh
  exact from_slice box hl hr (by nlinarith) hC' hC hν hν' hp hp'
    (hp.actual box hC hc hc2 hh.1.1.1) (hp'.actual box.swapped hC hc hc2 hh.1.1.2)
    hcpl ht ht' hf hf' hh.1.2 hh.2


theorem one_orientation {f F d α : ℝ}
    (hz : 0 ≤ Z) (hzx : Z ≤ X) (hzy : Z ≤ Y) (hd : X+Y ≤ 1+Z)
    (hc : 0 < C) (hc2 : C^2=1/2)
    (hp : Price X Y Z C ξ μ₁) (hp' : Price Y X Z C ξ' μ)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hf : Blocked X Y Z C ξ t) (hf' : Blocked Y X Z C ξ' t)
    (o : Obstacle X Y Z C ξ t μ f F d α) (hs : Y*μ ≤ X*μ₁) :
    X=1/2 ∧ μ₁=0 ∧ μ=0 ∧ t=0 ∧ Z=0 := by
  have hw : ∃ ν : ℝ, 0 ≤ ν ∧ ν ≤ μ₁ ∧ X*ν=Y*μ := by
    have hu := mul_nonneg (hz.trans hzy) hp'.nu_nonneg
    rcases (hz.trans hzx).eq_or_lt with h|h
    · exact ⟨0,le_rfl,hp.nu_nonneg,by rw [← h,zero_mul] at hs ⊢; exact le_antisymm hu hs⟩
    exact ⟨Y*μ/X,div_nonneg hu h.le,(div_le_iff₀ h).mpr (by linarith),mul_div_cancel₀ _ h.ne'⟩
  obtain ⟨ν,hν,hν',he⟩ := hw
  have h := exhaust hz hzx hzy hd hc hc2 hν hν' hp hp' he ht ht' hf hf'
  apply terminal_contact o hc hc2 ht ht' hp.nonneg hp'.nu_nonneg he hν'
  exact h.elim (fun h => full_terminal hzx hzy hd hc hc2 hν hν' hp hp' he ht ht' hf hf'
    (core_outside h)) id

theorem scalar_contact {f F d α f' F' d' α' : ℝ}
    (hz : 0 ≤ Z) (hzx : Z ≤ X) (hzy : Z ≤ Y) (hd : X+Y ≤ 1+Z)
    (hc : 0 < C) (hc2 : C^2=1/2)
    (hp : Price X Y Z C ξ μ₁) (hp' : Price Y X Z C ξ' μ)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hf : Blocked X Y Z C ξ t) (hf' : Blocked Y X Z C ξ' t)
    (o : Obstacle X Y Z C ξ t μ f F d α)
    (o' : Obstacle Y X Z C ξ' t μ₁ f' F' d' α') :
    X=1/2 ∧ Y=1/2 ∧ μ₁=0 ∧ μ=0 ∧ t=0 ∧ Z=0 :=
  exchange _ _ _ _ _ _ (one_orientation hz hzx hzy hd hc hc2 hp hp' ht ht' hf hf' o)
    (one_orientation hz hzy hzx (by linarith) hc hc2 hp' hp ht ht' hf' hf o')

end Fan
end OpenQuantumProblem15
