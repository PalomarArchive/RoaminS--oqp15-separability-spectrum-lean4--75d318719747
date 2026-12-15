module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanBox
public import OQP15.FanWeights

@[expose] public section

namespace OpenQuantumProblem15

namespace Fan

variable {X Y Z C ξ ξ' t ν μ μ₁ : ℝ} {l u v w r R a a' rad : ℕ}

def Terminal (X Y Z ξ ξ' ν μ μ₁ t : ℝ) : Prop :=
  ∃ l u v w r R a a' rad n N tl T A B : ℕ,
    Physical X Y Z l u v w r R ∧ R ≤ u ∧ R ≤ w ∧
    ξ ≤ 1-X+val a-μ₁ ∧ ξ' ≤ 1-Y+val a'-μ ∧
    s*up (parabola (ceilHalf (s-v)) (l-R) (u-r)) (parabola (ceilHalf w) r R) ≤ rad*rad ∧
    val n ≤ ν ∧ ν ≤ val N ∧ val tl ≤ t ∧ t ≤ val T ∧
    quadratic l u v w r R a rad n N tl T A B = true

theorem from_slice (b : Physical X Y Z l u v w r R) (hu : R ≤ u) (hw : R ≤ w)
    (hc : 1/2 ≤ C) (hc' : C ≤ val p) (hC : val c ≤ C)
    (hν : 0 ≤ ν) (hν' : ν ≤ μ₁) (hp : Price X Y Z C ξ μ₁) (hp' : Price Y X Z C ξ' μ)
    (he : ξ ≤ 1-X+val a-μ₁) (he' : ξ' ≤ 1-Y+val a'-μ)
    (hcpl : X*ν=Y*μ) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hf : Blocked X Y Z C ξ t) (hf' : Blocked Y X Z C ξ' t)
    (hd : rad=0 ∨ s*up (parabola (ceilHalf (s-v)) (l-R) (u-r))
      (parabola (ceilHalf w) r R) ≤ rad*rad)
    {d : Slice} (hs : Slice.test l u v w r R a a' rad d 0 (ceilHalf (s-l)) 0 h = true) :
    Terminal X Y Z ξ ξ' ν μ μ₁ t := by
  have hn : InRange (s*ν) 0 (ceilHalf (s-l)) :=
    ⟨scaled_le.mpr (by simpa [val] using hν),le_scaled.mpr (hν'.trans (hp.nu_le.trans b.mass))⟩
  have hτ : InRange (s*t) 0 h :=
    ⟨scaled_le.mpr (by simpa [val] using ht),le_scaled.mpr (by rw [val_half_unit]; exact ht')⟩
  obtain ⟨n,N,tl,T,A,B,h₁,h₂,h₃,h₄,hr,hq⟩ := no_cut b hu hw hc hc' hC hp.nonneg (by linarith only [he,hν'])
    hp'.nonneg he' hp'.nu_nonneg hcpl ht ht' hf hf' (slice_active hn hτ hs)
  exact ⟨l,u,v,w,r,R,a,a',rad,n,N,tl,T,A,B,b,hu,hw,he,he',hd.resolve_left hr.ne',
    h₁,h₂,h₃,h₄,hq⟩

theorem exhaust (hz : 0 ≤ Z) (hzx : Z ≤ X) (hzy : Z ≤ Y) (hd : X+Y ≤ 1+Z)
    (hc : 0 < C) (hc2 : C^2=1/2)
    (hν : 0 ≤ ν) (hν' : ν ≤ μ₁) (hp : Price X Y Z C ξ μ₁) (hp' : Price Y X Z C ξ' μ)
    (hcpl : X*ν=Y*μ) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (hf : Blocked X Y Z C ξ t) (hf' : Blocked Y X Z C ξ' t) :
    Center (s*X) (s*Y) (s*Z) ∨ Terminal X Y Z ξ ξ' ν μ μ₁ t := by
  rcases real_cover X Y Z hz hzx hzy hd with h|⟨l,u,v,w,r,R,k,a,b,i,j,a',b',i',j',d,h,hu,hw,_,hh⟩
  · exact .inl h
  right
  have hC : val c ≤ C := by norm_num [val,c]; nlinarith
  have hC' : C ≤ val p := by norm_num [val,p]; nlinarith
  obtain ⟨box,hl,hr⟩ := tighten h hu hw hzx hzy (by linarith)
  simp only [checked,Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,Nat.ble_eq] at hh
  exact from_slice box hl hr (by nlinarith) hC' hC hν hν' hp hp'
    (hp.actual box hC hc hc2 hh.1.1.1) (hp'.actual box.swapped hC hc hc2 hh.1.1.2)
    hcpl ht ht' hf hf' hh.1.2 hh.2

end Fan
end OpenQuantumProblem15
