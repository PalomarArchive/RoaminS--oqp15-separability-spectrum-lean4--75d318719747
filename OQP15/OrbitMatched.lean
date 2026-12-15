module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.OrbitDouble
public import OQP15.OrbitFinance

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitWeight
open RankTwo
variable {x y : V} {C E : ℝ} {T : Factor}

noncomputable def base (E : ℝ) (x : V) (T : Factor) (b : ℝ) :=
  (E:ℂ) • (1:Factor)-(b:ℂ) • P (last x)+T

noncomputable def response (E : ℝ) (x : V) (T : Factor) (b : ℝ) :=
  (base E x T b)⁻¹

theorem top_positive (hc : 0 < C) (h : Contact x y) (ha : Aligned x y)
    (hr : 0 < C^2-(1-tailMass x)*tailMass x-C*(1-tailMass x)/2)
    (hn : tailMass x < 1) (U : Basis2) :
    let a := U.val 0
    let b := U.val 1
    let p := pay C x a b
    let q := pay C x b a
    ((C:ℂ) • (1:Factor)-(q:ℂ) • P (last x)-((q/p:ℝ):ℂ) • P (line x a)).PosSemidef := by
  obtain ⟨B,h₀,h₁⟩ := swap_basis U
  have hp := pay_positive hc h ha hr hn U
  have hq := pay_positive hc h ha hr hn B
  rw [h₀,h₁] at hq
  have he : tailMass x=lengthSq (last x) := by simp [tailMass,lengthSq,last,ha.2.1]
  obtain ⟨h₁,h₂⟩ := finance hc h ha hr hn U
  rw [he] at h₁ h₂
  exact double_sub hc hq.le (div_nonneg hq.le hp.le) h₁ h₂

theorem base_pos (hc : 0 < C) (h : Contact x y) (ha : Aligned x y)
    (hr : 0 < C^2-(1-tailMass x)*tailMass x-C*(1-tailMass x)/2)
    (hn : tailMass x < 1) (ht : T.PosSemidef) (hg : C<E) (U : Basis2) :
    let a := U.val 0
    let b := U.val 1
    let p := pay C x a b
    let q := pay C x b a
    (base E x T q).PosDef ∧ (base E x T q-((q/p:ℝ):ℂ) • P (line x a)).PosDef := by
  let a := U.val 0
  let b := U.val 1
  let p := pay C x a b
  let q := pay C x b a
  let R := ((q/p:ℝ):ℂ) • P (line x a)
  have he : base E x T q-R = ((E-C:ℝ):ℂ) • (1:Factor)+
      ((C:ℂ) • (1:Factor)-(q:ℂ) • P (last x)-R+T) := by
    rw [base,Complex.ofReal_sub,sub_smul]
    abel
  have hh : (base E x T q-R).PosDef := by
    rw [he]
    exact (PosDef.one.smul (by exact_mod_cast sub_pos.mpr hg : (0:ℂ)<((E-C:ℝ):ℂ))).add_posSemidef
      ((top_positive hc h ha hr hn U).add ht)
  obtain ⟨B,h₀,h₁⟩ := swap_basis U
  have hp : 0 < p := pay_positive hc h ha hr hn U
  have hq : 0 < q := by unfold q a b; rw [← h₀,← h₁]; exact pay_positive hc h ha hr hn B
  have hs : R.PosSemidef := (posSemidef_vecMulVec_self_star _).smul
    (by exact_mod_cast (div_pos hq hp).le : (0:ℂ) ≤ ((q/p:ℝ):ℂ))
  exact ⟨by simpa only [sub_add_cancel] using hh.add_posSemidef hs,hh⟩

theorem matched (hc : 0 < C) (h : Contact x y) (ha : Aligned x y)
    (hr : 0 < C^2-(1-tailMass x)*tailMass x-C*(1-tailMass x)/2)
    (hn : tailMass x < 1) (ht : T.PosSemidef) (hg : C<E) :
    ∃ U : Basis2, gain C x y (response E x T) (U.val 0) (U.val 1) =
      gain C x y (response E x T) (U.val 1) (U.val 0) := by
  apply equalize_of_positive hc h ha hr hn
  · intro U
    obtain ⟨B,h₀,h₁⟩ := swap_basis U
    have hh := (base_pos hc h ha hr hn ht hg B).1
    rw [h₀,h₁] at hh
    exact inverse_cts (by unfold base; fun_prop) hh
  · intro U
    obtain ⟨B,h₀,h₁⟩ := swap_basis U
    have hq := pay_positive hc h ha hr hn B
    rw [h₀,h₁] at hq
    obtain ⟨hp,hs⟩ := base_pos hc h ha hr hn ht hg U
    exact sub_pos.mpr (inverse_gap (pay_positive hc h ha hr hn U) hq hp hs)

end OrbitWeight
end OpenQuantumProblem15
