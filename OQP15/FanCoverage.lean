module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.Fan.Complete
public import OQP15.OrbitSOS

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Fan

def InRange (x : ℝ) (l u : ℕ) := (l : ℝ) ≤ x ∧ x ≤ u

def InBox (x y z : ℝ) (l u v w r R : ℕ) :=
  InRange x l u ∧ InRange y v w ∧ InRange z r R

def Center (x y z : ℝ) := InBox x y z 47000000 53000000 47000000 53000000 0 1000000

def Outside (x y z : ℝ) :=
  ∃ l u v w r R rad a b i j a' b' i' j' tree,
    InBox x y z l u v w r R ∧ u ≤ s ∧ w ≤ s ∧ R ≤ s ∧
      checked l u v w r R rad a b i j a' b' i' j' tree = true

theorem locate {x y z : ℝ} (hz : z ≤ x) (hz' : z ≤ y) (hf : x+y ≤ s+z)
    {l u v w r R : ℕ} (H : Cover l u v w r R)
    (hx : InBox x y z l u v w r R) : Center x y z ∨ Outside x y z := by
  induction H with
  | @void l u v w r R e =>
    obtain ⟨⟨hl,hu⟩,⟨hv,hw⟩,⟨hr,hR⟩⟩ := hx
    simp only [Bool.or_eq_true,Nat.blt_eq] at e
    rcases e with (h|h)|h
    · have h' : (u:ℝ) < r := by exact_mod_cast h
      linarith
    · have h' : (w:ℝ) < r := by exact_mod_cast h
      linarith
    · have h' : (s:ℝ)+R < (l:ℝ)+v := by exact_mod_cast h
      linarith
  | center => exact .inl hx
  | box k a b i j a' b' i' j' t e =>
    simp only [Bool.and_eq_true,Nat.ble_eq] at e
    exact .inr ⟨_,_,_,_,_,_,k,a,b,i,j,a',b',i',j',t,hx,e.1.1.1,e.1.1.2,e.1.2,e.2⟩
  | @wcut l u v w r R m _ _ h₁ h₂ =>
    rcases le_total x (m:ℝ) with h|h
    · exact h₁ ⟨⟨hx.1.1,h⟩,hx.2⟩
    · exact h₂ ⟨⟨h,hx.1.2⟩,hx.2⟩
  | @vcut l u v w r R m _ _ h₁ h₂ =>
    rcases le_total y (m:ℝ) with h|h
    · exact h₁ ⟨hx.1,⟨hx.2.1.1,h⟩,hx.2.2⟩
    · exact h₂ ⟨hx.1,⟨h,hx.2.1.2⟩,hx.2.2⟩
  | @rcut l u v w r R m _ _ h₁ h₂ =>
    rcases le_total z (m:ℝ) with h|h
    · exact h₁ ⟨hx.1,hx.2.1,hx.2.2.1,h⟩
    · exact h₂ ⟨hx.1,hx.2.1,h,hx.2.2.2⟩

def Active (l u v w r R a a' rad : ℕ) (ν τ : ℝ) :=
  (∃ n j e : ℕ, (n:ℝ) ≤ ν ∧ (e=0 ∨ (e:ℝ)-1 < τ) ∧
    (metric l u v w r R a n j e = true ∨
      (0 < w ∧ 2*lo (dn l n) w ≤ s-v ∧ metric v w l u r R a' (lo (dn l n) w) j e = true))) ∨
  (∃ n N t T A Y : ℕ, InRange ν n N ∧ InRange τ t T ∧ 0 < rad ∧
    quadratic l u v w r R a rad n N t T A Y = true)

theorem slice_active {l u v w r R a a' rad : ℕ} {ν τ : ℝ} {d : Slice} {n N t T : ℕ}
    (hν : InRange ν n N) (hτ : InRange τ t T)
    (h : Slice.test l u v w r R a a' rad d n N t T = true) :
    Active l u v w r R a a' rad ν τ := by
  induction d generalizing n N t T with
  | empty => simp [Slice.test] at h
  | q A Y =>
    rw [Slice.test,Bool.and_eq_true,Nat.blt_eq] at h
    exact .inr ⟨n,N,t,T,A,Y,hν,hτ,h⟩
  | n i d₁ d₂ h₁ h₂ =>
    simp only [Slice.test,Bool.and_eq_true] at h
    rcases le_total ν (i:ℝ) with h'|h'
    · exact h₁ ⟨hν.1,h'⟩ hτ h.1.2
    · exact h₂ ⟨h',hν.2⟩ hτ h.2
  | t i d₁ d₂ h₁ h₂ =>
    simp only [Slice.test,Bool.and_eq_true] at h
    rcases le_total τ (i:ℝ) with h'|h'
    · exact h₁ hν ⟨hτ.1,h'⟩ h.1.2
    · exact h₂ hν ⟨h',hτ.2⟩ h.2
  | cut j e child ih =>
    simp only [Slice.test,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq] at h
    by_cases hit : e=0 ∨ (e:ℝ)-1 < τ
    · refine .inl ⟨n,j/2,e,hν.1,hit,?_⟩
      have hh := h.1
      cases hbit : Nat.beq (j%2) 0 <;> simp only [hbit,Bool.cond_true,Bool.cond_false,Bool.and_eq_true,
        Nat.blt_eq,Nat.ble_eq] at hh
      · exact .inr ⟨hh.1.1,hh.1.2,hh.2⟩
      · exact .inl hh
    · push Not at hit
      have he : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr hit.1
      have hc : τ ≤ ((e-1:ℕ):ℝ) := by rw [Nat.cast_sub he,Nat.cast_one]; exact hit.2
      rcases h.2 with he'|he'
      · have het : (e:ℝ) ≤ t := by exact_mod_cast he'
        linarith [hit.2,hτ.1]
      · exact ih hν ⟨hτ.1,hc⟩ he'.2

theorem real_cover (x y z : ℝ) (hz : 0 ≤ z) (hzx : z ≤ x) (hzy : z ≤ y)
    (hf : x+y ≤ 1+z) :
    Center (s*x) (s*y) (s*z) ∨ Outside (s*x) (s*y) (s*z) := by
  apply locate (H:=covered)
  all_goals norm_num [s,InBox,InRange]; repeat' first | constructor | linarith

end Fan
end OpenQuantumProblem15
