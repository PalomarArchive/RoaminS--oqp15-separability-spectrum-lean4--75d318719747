module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.ProductSize
public import OQP15.ProductDirection

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Maximal
open PurityContact Compress
variable {n m : ℕ}

noncomputable def distFactor (z : ℝ) := Real.sqrt (1+z^2)

theorem dist_pos (z : ℝ) : 0 < distFactor z := by unfold distFactor; positivity

theorem dist_sq (z : ℝ) : distFactor z ^ 2 = 1+z^2 :=
  Real.sq_sqrt (by positivity)

structure Data (i : Fin n) (j : Fin m) (W R : State n m)
    (X T : Vec n m) (H : State n m) (r : ℝ) (z w : ℝ) : Prop where
  hx : Far i j X
  ht : Far i j T
  hu : star X ⬝ᵥ X = 1
  hv : star T ⬝ᵥ T = 1
  hs : Sized H r
  hh : H.IsHermitian
  he : H *ᵥ center i j = 0
  hg : partialTranspose H *ᵥ center i j = 0
  hdiag : ∀ k l, k = i ∨ l = j → 0 ≤ (H (k,l) (k,l)).re
  hneg : ((H + (r*w) • correction (center i j) X T z (distFactor z)) * R).trace.re < 0
  hscale : ∃ q : ℝ, 0 < q ∧ z*w = q*r ∧
    remnant i j W ((z:ℂ) • X) ((w:ℂ) • T) = q • H

theorem data_of_bad (hn : 2 ≤ n) (hm : 2 ≤ m)
    {i : Fin n} {j : Fin m} {W R : State n m}
    (hw : IsProductPositive W) (hp : Peaked W i j) (hc : W (i,j) (i,j) = 1)
    (hr : IsAbsolutelyPPT R) (hne : (W*R).trace.re < 0) :
    let e := center i j
    ∃ X T H r, Data i j W R X T H r (size (W *ᵥ e-e)) (size (partialTranspose W *ᵥ e-e)) := by
  let e := center i j
  let x := W *ᵥ e - e
  let t := partialTranspose W *ᵥ e - e
  let z := size x
  let w := size t
  let d := distFactor z
  let E := remnant i j W x t
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hwt : 0 ≤ w := Real.sqrt_nonneg _
  obtain ⟨hx,ht⟩ := far_col hw.1 hp hc
  obtain ⟨X,hX,hu,hx'⟩ := far_direction hn hm hx
  obtain ⟨T,hT,hv,ht'⟩ := far_direction hn hm ht
  change x = (z:ℂ) • X at hx'
  change t = (w:ℂ) • T at ht'
  have hi := detected_test hr hne hX ht hu (dist_pos z) (dist_sq z)
  have he : ((E + (z*w*w) • correction e X T z d) * R).trace.re < 0 := by
    change ((remnant i j W ((z:ℂ) • X) t + errorTerm (spin e X z d) d t) * R).trace.re < 0 at hi
    rw [← hx',show errorTerm (spin e X z d) d t = _ from
      (congrArg (errorTerm (spin e X z d) d) ht').trans
        (error_identity e X T w (dist_pos z) (dist_sq z))] at hi
    exact hi
  obtain ⟨q,H,r,hq,hE,hq',hs⟩ := normalize_pair (E:=E) (mul_nonneg hz hwt)
    (by intro a b; simp [a,b] at he)
  have hh : H = q⁻¹ • E := by rw [hE,smul_smul,inv_mul_cancel₀ hq.ne',one_smul]
  obtain ⟨h0,h1⟩ := residual_null hw.1 hp hc
  change E *ᵥ e = 0 at h0
  change partialTranspose E *ᵥ e = 0 at h1
  refine ⟨X,T,H,r,hX,hT,hu,hv,hs,?_,?_,?_,?_,?_,q,hq,hq',?_⟩
  · rw [hh]
    exact (residual_hermitian hw.1 _ _ _ _).smul (show IsSelfAdjoint q⁻¹ from star_trivial _)
  · rw [hh,smul_mulVec,h0,smul_zero]
  · have hl : partialTranspose H = q⁻¹ • partialTranspose E := by rw [hh]; rfl
    rw [hl,smul_mulVec,h1,smul_zero]
  · intro k l hk
    rw [hh,Matrix.smul_apply,Complex.real_smul,Complex.re_ofReal_mul]
    exact mul_nonneg (inv_nonneg.mpr hq.le) (residual_diag hw hc hx ht k l hk)
  · rw [hE,hq',mul_assoc,← smul_smul,← smul_add,Matrix.smul_mul,trace_smul,
      Complex.real_smul,Complex.re_ofReal_mul] at he
    exact neg_of_mul_neg_right he hq.le
  · rw [← hx',← ht']
    exact hE

end Maximal
end OpenQuantumProblem15
