module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.OrbitContinuous

@[expose] public section

/- OQP15.OrbitEqualize -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitWeight
open RankTwo

abbrev Operator := ℝ → Factor

noncomputable def deno (C : ℝ) (x : V) (M : Operator) (a b : R2) :=
  pay C x a b / pay C x b a - (star (line x a) ⬝ᵥ M (pay C x b a) *ᵥ line x a).re

noncomputable def gain (C : ℝ) (x y : V) (M : Operator) (a b : R2) :=
  (star (line x a) ⬝ᵥ M (pay C x b a) *ᵥ line y a) / (deno C x M a b:ℂ)

theorem mixed_phase (M : Factor) (a b : R3) {s : ℂ} (hs : ‖s‖=1) :
    star (s • a) ⬝ᵥ M *ᵥ (s • b) = star a ⬝ᵥ M *ᵥ b := by
  rw [Matrix.mulVec_smul,star_smul,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,← mul_assoc,mul_comm (star s),Complex.star_def,Complex.mul_conj',hs]
  norm_num

theorem gain_phase (C : ℝ) (x y : V) (M : Operator) (a b : R2) {s t : ℂ}
    (hs : ‖s‖=1) (ht : ‖t‖=1) :
    gain C x y M (s • a) (t • b) = gain C x y M a b := by
  unfold gain deno
  rw [pay_smul _ _ _ _ hs ht,pay_smul _ _ _ _ ht hs,line_smul,line_smul,
    mixed_phase _ _ _ hs,mixed_phase _ _ _ hs]

theorem equalize (C : ℝ) (x y : V) (M : Operator)
    (h : Continuous fun U : Basis2 => gain C x y M (U.val 0) (U.val 1))
    (h' : Continuous fun U : Basis2 => gain C x y M (U.val 1) (U.val 0)) :
    ∃ U : Basis2, gain C x y M (U.val 0) (U.val 1) = gain C x y M (U.val 1) (U.val 0) := by
  obtain ⟨U,hu⟩ := balance _ (h.sub h') (by
    intro U V a b ha hb hl hr
    simp only [Pi.sub_apply]
    rw [hl,hr,gain_phase _ _ _ _ _ _ ha hb,gain_phase _ _ _ _ _ _ hb ha,neg_sub])
  exact ⟨U,sub_eq_zero.mp hu⟩

end OrbitWeight
end OpenQuantumProblem15

end

/- OQP15.OrbitQuotient -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitWeight
open RankTwo
variable {x y : V} {C : ℝ} {M : Operator}

theorem mixed_cts {a b : Basis2 → R3} {L : Basis2 → Factor}
    (ha : Continuous a) (hb : Continuous b) (hl : Continuous L) :
    Continuous (fun U => star (a U) ⬝ᵥ L U *ᵥ b U) := by
  simp only [mulVec,dotProduct,Pi.star_apply]
  refine continuous_finsetSum _ fun i _ =>
    (((continuous_apply i).comp ha).star.mul ?_)
  exact continuous_finsetSum _ fun j _ =>
    (hl.matrix_elem i j).mul ((continuous_apply j).comp hb)

theorem gain_cts (hc : 0 < C) (h : Contact x y) (ha : Aligned x y)
    (hr : 0 < C^2-(1-tailMass x)*tailMass x-C*(1-tailMass x)/2)
    (i j : Fin 2)
    (hm : Continuous (fun U : Basis2 => M (pay C x (U.val j) (U.val i))))
    (hp : ∀ U : Basis2, 0 < pay C x (U.val j) (U.val i))
    (hd : ∀ U : Basis2, 0 < deno C x M (U.val i) (U.val j)) :
    Continuous fun U : Basis2 => gain C x y M (U.val i) (U.val j) := by
  have hx := (line_continuous x).comp (row_cts i)
  have hy := (line_continuous y).comp (row_cts i)
  apply (mixed_cts hx hy hm).div
  · exact Complex.continuous_ofReal.comp (((pay_cts hc h ha hr i j).div
      (pay_cts hc h ha hr j i) (fun U => (hp U).ne')).sub
      (Complex.continuous_re.comp (mixed_cts hx hx hm)))
  · intro U
    exact Complex.ofReal_ne_zero.mpr (hd U).ne'

theorem equalize_of_positive (hc : 0 < C) (h : Contact x y) (ha : Aligned x y)
    (hr : 0 < C^2-(1-tailMass x)*tailMass x-C*(1-tailMass x)/2)
    (hn : tailMass x < 1)
    (hm : ∀ U : Basis2, ContinuousAt M (pay C x (U.val 0) (U.val 1)))
    (hd : ∀ U : Basis2, 0 < deno C x M (U.val 0) (U.val 1)) :
    ∃ U : Basis2, gain C x y M (U.val 0) (U.val 1) = gain C x y M (U.val 1) (U.val 0) := by
  have hp := pay_positive hc h ha hr hn
  apply equalize
  · apply gain_cts hc h ha hr
    · apply continuous_iff_continuousAt.mpr
      intro U
      obtain ⟨B,h₀,h₁⟩ := swap_basis U
      have hh := hm B
      rw [h₀,h₁] at hh
      exact hh.comp (f:=fun U : Basis2 => pay C x (U.val 1) (U.val 0)) (pay_cts hc h ha hr 1 0).continuousAt
    · intro U
      obtain ⟨B,h₀,h₁⟩ := swap_basis U
      rw [← h₀,← h₁]
      exact hp B
    · exact hd
  · apply gain_cts hc h ha hr
    · exact continuous_iff_continuousAt.mpr fun U =>
        (hm U).comp (f:=fun U : Basis2 => pay C x (U.val 0) (U.val 1)) (pay_cts hc h ha hr 0 1).continuousAt
    · exact hp
    · intro U
      obtain ⟨B,h₀,h₁⟩ := swap_basis U
      rw [← h₀,← h₁]
      exact hd B

end OrbitWeight
end OpenQuantumProblem15

end

/- OQP15.OrbitInverse -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitWeight
open RankTwo

noncomputable def P (u : R3) := vecMulVec u (star u)

theorem P_act (u v : R3) : P u *ᵥ v = (star u ⬝ᵥ v) • u := by
  ext i
  simp only [mulVec,dotProduct,P,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem inverse_cts {K : Operator} (h : Continuous K) {d : ℝ} (hd : (K d).PosDef) :
    ContinuousAt (fun t => (K t)⁻¹) d := by
  have hn := hd.posSemidef.posDef_iff_det_ne_zero.mp hd
  refine (continuousAt_matrix_inv (K d) ?_).comp h.continuousAt
  rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
  exact continuousAt_inv₀ hn

theorem inverse_gap {A : Factor} {u : R3} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : A.PosDef) (hq : (A-((b/a:ℝ):ℂ) • P u).PosDef) :
    (star u ⬝ᵥ A⁻¹ *ᵥ u).re < a/b := by
  let v := A⁻¹ *ᵥ u
  have hv : A *ᵥ v = u := by
    rw [show v=A⁻¹ *ᵥ u by rfl,mulVec_mulVec,Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (hp.posSemidef.posDef_iff_det_ne_zero.mp hp)),one_mulVec]
  by_cases hn : v = 0
  · change (star u ⬝ᵥ v).re < _
    rw [hn,dotProduct_zero,Complex.zero_re]
    positivity
  have he : star u ⬝ᵥ v = star v ⬝ᵥ A *ᵥ v := by
    conv_lhs => rw [← hv]
    rw [star_mulVec,hp.isHermitian.eq,← dotProduct_mulVec]
  obtain ⟨hl,hi⟩ := Complex.pos_iff.mp (hp.dotProduct_mulVec_pos hn)
  let t := (star v ⬝ᵥ A *ᵥ v).re
  have ht : star v ⬝ᵥ A *ᵥ v=(t:ℂ) := Complex.ext rfl (by simpa using hi.symm)
  have hh := (Complex.pos_iff.mp (hq.dotProduct_mulVec_pos hn)).1
  rw [sub_mulVec,smul_mulVec,P_act,he,dotProduct_sub,dotProduct_smul,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,← hv] at hh
  rw [ht,← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.ofReal_re] at hh
  change (star u ⬝ᵥ v).re < a/b
  rw [he]
  change t<a/b
  have hh' : 0 < t*(1-b/a*t) := by linarith only [hh]
  have h₀ := pos_of_mul_pos_right hh' (show 0 ≤ t from hl.le)
  field_simp at h₀ ⊢
  linarith

end OrbitWeight
end OpenQuantumProblem15

end

/- OQP15.OrbitOuter -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitWeight
open RankTwo

theorem scalar_outer {ι : Type} [Fintype ι] {A : Matrix ι ι ℂ}
    {x y : ι → ℂ} {r : ℝ} (ha : A.PosSemidef) (he : A *ᵥ y=x)
    (hr : 0 ≤ r) (hu : r*(star y ⬝ᵥ x).re ≤ 1) :
    (A-(r:ℂ) • vecMulVec x (star x)).PosSemidef := by
  apply posSemidef_iff_dotProduct_mulVec.mpr
  have hh := (posSemidef_vecMulVec_self_star x).smul (show 0 ≤ (r:ℂ) by exact_mod_cast hr)
  refine ⟨ha.isHermitian.sub hh.isHermitian,fun v => ?_⟩
  let z := star x ⬝ᵥ v
  have hz : star y ⬝ᵥ A *ᵥ v=z := by
    unfold z
    rw [← he,star_mulVec,ha.isHermitian.eq,← dotProduct_mulVec]
  have hv : star v ⬝ᵥ x = star z := by
    simp only [z,dotProduct,star_sum,Pi.star_apply,star_mul,star_star]
  have ht : star y ⬝ᵥ x = (((star y ⬝ᵥ x).re : ℝ):ℂ) :=
    Complex.ext rfl (by rw [← he,Complex.ofReal_im]; exact ha.isHermitian.im_star_dotProduct_mulVec_self y)
  have hc : 0 ≤ (r:ℂ)*(1-(r:ℂ)*(star y ⬝ᵥ x))*(z*star z) := by
    rw [ht,Complex.star_def,Complex.mul_conj',← Complex.ofReal_pow,
      ← Complex.ofReal_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
      ← Complex.ofReal_mul,← Complex.ofReal_mul]
    exact_mod_cast mul_nonneg (mul_nonneg hr (sub_nonneg.mpr hu)) (sq_nonneg ‖z‖)
  have hp := add_nonneg (ha.dotProduct_mulVec_nonneg (v-((r:ℂ)*z) • y)) hc
  have hd : vecMulVec x (star x) *ᵥ v=z • x := by
    ext i
    simp only [mulVec,dotProduct,z,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [sub_mulVec,smul_mulVec,hd,dotProduct_sub,dotProduct_smul,dotProduct_smul,hv,
    smul_eq_mul,smul_eq_mul]
  rw [mulVec_sub,Matrix.mulVec_smul,he,star_sub,star_smul,sub_dotProduct,
    smul_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_smul,dotProduct_smul,
    hz,hv,smul_eq_mul,smul_eq_mul,smul_eq_mul,star_mul,show star (r:ℂ)=(r:ℂ) by simp] at hp
  convert hp using 1
  ring

theorem ip_length (z : R3) : star z ⬝ᵥ z=(lengthSq z:ℂ) := by
  simp [dotProduct,Fin.sum_univ_succ,lengthSq,← Complex.mul_conj',mul_comm,add_assoc]

theorem scalar_sub {z : R3} {C d : ℝ} (hc : 0 < C) (hd : 0 ≤ d)
    (hh : d*lengthSq z ≤ C) :
    ((C:ℂ) • (1:Factor)-(d:ℂ) • P z).PosSemidef := by
  apply scalar_outer (y:=(C:ℂ)⁻¹ • z) (PosSemidef.one.smul (by exact_mod_cast hc.le : 0 ≤ (C:ℂ))) _ hd
  · rw [star_smul,smul_dotProduct,ip_length,smul_eq_mul,Complex.star_def,map_inv₀,
      Complex.conj_ofReal,← Complex.ofReal_inv,← Complex.ofReal_mul,Complex.ofReal_re]
    field_simp
    linarith
  · rw [smul_mulVec,one_mulVec,smul_smul,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne'),one_smul]

end OrbitWeight
end OpenQuantumProblem15

end

/- OQP15.OrbitDouble -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitWeight
open RankTwo

theorem double_sub {x z : R3} {C d r : ℝ} (hc : 0 < C) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (hh : d*lengthSq z < C)
    (hb : r*(lengthSq x+d*‖star z ⬝ᵥ x‖^2/(C-d*lengthSq z)) ≤ C) :
    ((C:ℂ) • (1:Factor)-(d:ℂ) • P z-(r:ℂ) • P x).PosSemidef := by
  let k := d/(C-d*lengthSq z)
  let a := star z ⬝ᵥ x
  let y := (C:ℂ)⁻¹ • (x+((k:ℂ)*a) • z)
  have hc' := Complex.ofReal_ne_zero.mpr hc.ne'
  have hk : (k:ℂ)*((C:ℂ)-(d:ℂ)*(lengthSq z:ℂ))=(d:ℂ) := by
    rw [← Complex.ofReal_mul,← Complex.ofReal_sub,← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (div_mul_cancel₀ _ (sub_pos.mpr hh).ne')
  have he : ((C:ℂ) • (1:Factor)-(d:ℂ) • P z) *ᵥ y=x := by
    rw [sub_mulVec,smul_mulVec,one_mulVec,smul_mulVec,P_act]
    unfold y
    rw [smul_smul,mul_inv_cancel₀ hc',one_smul,dotProduct_smul,dotProduct_add,
      dotProduct_smul,ip_length,smul_eq_mul,smul_eq_mul,smul_smul]
    have eq : (d:ℂ)*((C:ℂ)⁻¹*(a+(k:ℂ)*a*(lengthSq z:ℂ)))=(k:ℂ)*a := by
      field_simp
      linear_combination -a*hk
    rw [eq,add_sub_cancel_right]
  refine scalar_outer (scalar_sub hc hd hh.le) he hr ?_
  have hi : star x ⬝ᵥ z=star a := by
    simp only [a,dotProduct,star_sum,Pi.star_apply,star_mul,star_star]
  have hv : star y ⬝ᵥ x = ((C⁻¹*(lengthSq x+k*‖a‖^2):ℝ):ℂ) := by
    have hh' : star x ⬝ᵥ y=star y ⬝ᵥ x := by
      rw [← he,star_mulVec,(scalar_sub hc hd hh.le).isHermitian.eq,← dotProduct_mulVec]
    rw [← hh']
    unfold y
    rw [dotProduct_smul,dotProduct_add,dotProduct_smul,ip_length,hi,
      smul_eq_mul,smul_eq_mul,mul_assoc,Complex.star_def,Complex.mul_conj']
    push_cast
    rfl
  rw [hv,Complex.ofReal_re]
  unfold k a
  field_simp at hb ⊢
  linarith

end OrbitWeight
end OpenQuantumProblem15

end
