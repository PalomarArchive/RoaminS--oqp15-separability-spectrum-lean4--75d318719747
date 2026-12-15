module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanFixed

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Fan

theorem upper_endpoint (cost m R gl gh e : ℕ)
    (hl : up cost gl < dn m e)
    (hh : up cost gh < dn m (dn R gh+e-up R gl)) :
    val cost*val gl < val m*val e ∧
    val cost*val gh < val m*(val e+val R*(val gh-val gl)) := by
  constructor
  · exact lt_of_le_of_lt (val_up _ _) ((val_lt hl).trans_le (val_dn _ _))
  · have hb : 0 < dn R gh+e-up R gl := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h] at hh
      simp [dn] at hh
      exact Nat.not_lt_zero _ hh
    have hu := (val_lt hh).trans_le (val_dn _ _)
    rw [val_sub (show up R gl ≤ dn R gh+e by omega),val_add] at hu
    apply lt_of_le_of_lt (val_up _ _) (hu.trans_le _)
    exact mul_le_mul_of_nonneg_left (by linarith only [val_dn R gh,val_up R gl]) (val_nonneg _)

theorem weighted_strict (u J cost R U base gl gh t T x X A Y a n N q t₀ r : ℕ)
    (hw : weights u J cost R U base gl gh t T x X A Y a n N q t₀ r = true)
    (α β v τ z G : ℝ) (ha : α^2 ≤ val u) (hb : β^2 ≤ val J) (hv : v^2 ≤ val cost*G)
    (ht : val t ≤ τ^2) (ht' : τ^2 ≤ val T)
    (hx : val x ≤ z^2) (hx' : z^2 ≤ val X)
    (hg : val gl ≤ G) (hg' : G ≤ val gh) :
    (α*τ+β*z+v)^2 < val R*(val base+(G-val gl)+τ^2)+val U*z^2 ∨
      (a=0 ∧ A=R ∧ Y=R ∧ n=0 ∧ t₀=0 ∧ r=0 ∧ N=ceilHalf q ∧
       α^2+β^2+val cost < val R) := by
  simp only [weights,Bool.and_eq_true,Bool.or_eq_true,Nat.blt_eq,Nat.ble_eq,Nat.beq_eq] at hw
  obtain ⟨⟨⟨⟨hA,hY⟩,hm⟩,hpm⟩,hw⟩ := hw
  let m := s-hi u A-hi J Y
  have hm' : 0 < val m := val_pos hm
  have hs := budget u J A Y hA hY hm
  rcases hw with he|he
  · obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,hc⟩,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,h₇⟩ := he
    right
    refine ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,?_⟩
    have hR : 0 < val R := val_pos (h₂ ▸ hA)
    have hcost : val cost < val m*val R := (val_lt hc).trans_le (val_dn _ _)
    rw [show val (s-hi u A-hi J Y)=val m by rfl,h₂,h₃,← add_div] at hs
    have h := (div_le_iff₀ hR).mp (le_sub_iff_add_le.mpr hs)
    linarith only [ha,hb,h,hcost]
  · left
    let e := dn R base+dn (R-A) t+dn (U-Y) x-(up (A-R) T+up (Y-U) X)
    have hlo : val e ≤ val R*val base+(val R-val A)*τ^2+(val U-val Y)*z^2 := by
      unfold e
      rw [val_sub hpm,val_add,val_add,val_add]
      linarith only [val_dn R base,lowerTerm R A t T _ ht ht',lowerTerm U Y x X _ hx hx']
    obtain ⟨hl,hh⟩ := upper_endpoint cost m R gl gh e he.1 he.2
    have hp : val cost*G < val m*((val e-val R*val gl)+val R*G) :=
      OrbitSOS.affine_strict _ _ _ _ _ _ _ hg hg' (by linarith only [hl]) (by linarith only [hh])
    have hq := OrbitSOS.weighted α β τ z v (val m) (val u) (val J) (val A) (val Y)
      ha hb (val_pos hA) (val_pos hY) hm' hs
    apply lt_of_mul_lt_mul_left _ hm'.le
    linarith only [hq,hv,hp,mul_le_mul_of_nonneg_left hlo hm'.le]

end Fan
end OpenQuantumProblem15
