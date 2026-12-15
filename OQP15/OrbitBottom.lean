module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.OrbitMatched

@[expose] public section

/- OQP15.OrbitUpper -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitWeight
open RankTwo

theorem scalar_flip (x y : R3) : star x ⬝ᵥ y = star (star y ⬝ᵥ x) := Schmidt.flip

theorem length_pos (x : R3) : 0 ≤ lengthSq x := by unfold lengthSq; positivity

theorem dot_est (x y : R3) : ‖star x ⬝ᵥ y‖^2 ≤ lengthSq x*lengthSq y := by
  have hh := gram (x 0) (x 1) (x 2) (y 0) (y 1) (y 2)
  have he : star x ⬝ᵥ y = star (x 0)*y 0+star (x 1)*y 1+star (x 2)*y 2 := by
    simp [dotProduct,Fin.sum_univ_succ,add_assoc]
  rw [he]
  refine le_trans (le_add_of_nonneg_left ?_) hh.le
  positivity

theorem combo (x y : R3) (a b : ℂ) :
    lengthSq (a • x+b • y) =
      lengthSq x*‖a‖^2+lengthSq y*‖b‖^2+2*(star a*b*(star x ⬝ᵥ y)).re := by
  have pair_sum (z : ℂ) : (2:ℂ)*(z.re:ℂ)=z+(starRingEnd ℂ) z := by
    apply Complex.ext <;> simp
    ring
  apply Complex.ofReal_injective
  rw [← ip_length,star_add,star_smul,star_smul,add_dotProduct,smul_dotProduct,
    smul_dotProduct,dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,
    dotProduct_smul,dotProduct_smul,ip_length,ip_length,scalar_flip y x]
  simp only [smul_eq_mul,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_ofNat,← Complex.mul_conj',Complex.star_def,pair_sum,
    map_mul,starRingEnd_self_apply]
  ring

theorem combo_est (x y : R3) (a b : ℂ) {L : ℝ} (hx : lengthSq x ≤ L)
    (hy : lengthSq y ≤ L)
    (hg : (L-lengthSq x)*(L-lengthSq y) = ‖star x ⬝ᵥ y‖^2) :
    lengthSq (a • x+b • y) ≤ L*(‖a‖^2+‖b‖^2) := by
  have he : 2*‖star a*b*(star x ⬝ᵥ y)‖ ≤
      (L-lengthSq x)*‖a‖^2+(L-lengthSq y)*‖b‖^2 := by
    have hu := sub_nonneg.mpr hx
    have hv := sub_nonneg.mpr hy
    apply le_of_sq_le_sq _ (by positivity)
    rw [norm_mul,norm_mul,norm_star,mul_pow,mul_pow,mul_pow,← hg]
    linarith only [sq_nonneg ((L-lengthSq x)*‖a‖^2-(L-lengthSq y)*‖b‖^2)]
  rw [combo]
  linarith only [he,Complex.re_le_norm (star a*b*(star x ⬝ᵥ y))]

theorem row_est (x y : R3) {L : ℝ} (hx : lengthSq x ≤ L) (hy : lengthSq y ≤ L)
    (hg : (L-lengthSq x)*(L-lengthSq y) = ‖star x ⬝ᵥ y‖^2) (v : R3) :
    ‖star x ⬝ᵥ v‖^2+‖star y ⬝ᵥ v‖^2 ≤ L*lengthSq v := by
  let a := star x ⬝ᵥ v
  let b := star y ⬝ᵥ v
  let s := ‖a‖^2+‖b‖^2
  have hs : 0 ≤ s := by unfold s; positivity
  have he : star (a • x+b • y) ⬝ᵥ v = (s:ℂ) := by
    rw [star_add,add_dotProduct,star_smul,star_smul,smul_dotProduct,smul_dotProduct,
      smul_eq_mul,smul_eq_mul]
    change star a*a+star b*b=(s:ℂ)
    unfold s
    rw [mul_comm (star a),mul_comm (star b),Complex.star_def,Complex.mul_conj',
      Complex.mul_conj',← Complex.ofReal_pow,← Complex.ofReal_pow,Complex.ofReal_add]
  have hh := (dot_est (a • x+b • y) v).trans
    (mul_le_mul_of_nonneg_right (combo_est x y a b hx hy hg) (length_pos _))
  rw [he,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hh
  change s ≤ _
  rcases hs.eq_or_lt with h|h
  · rw [← h]
    exact mul_nonneg ((length_pos x).trans hx) (length_pos _)
  apply le_of_mul_le_mul_left _ h
  change s^2 ≤ L*s*lengthSq v at hh
  linarith only [hh]

end OrbitWeight
end OpenQuantumProblem15

end

/- OQP15.OrbitMeasure -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitWeight
open RankTwo
variable {x y : V}

noncomputable def zeroRow (x : V) : R3 := fun i => x (0,i)
noncomputable def oneRow (x : V) : R3 := fun i => x (1,i)

theorem row_measure (h : Contact x y) (ha : Aligned x y) :
    let a := zeroRow x
    let b := oneRow x
    let L := 1-tailMass x-smallRoot x
    lengthSq a ≤ L ∧ lengthSq b ≤ L ∧
      (L-lengthSq a)*(L-lengthSq b) = ‖star a ⬝ᵥ b‖^2 := by
  let a := zeroRow x
  let b := oneRow x
  let L := 1-tailMass x-smallRoot x
  have hh : lengthSq a+lengthSq b = 1-tailMass x := by
    have hu := unit_sum h.frame.le
    rw [ha.2.1,norm_zero] at hu
    unfold lengthSq a b zeroRow oneRow tailMass
    linarith only [hu]
  obtain ⟨_,hs,hm⟩ := minor_spec h ha
  have hg : minorMass x+‖star a ⬝ᵥ b‖^2 = lengthSq a*lengthSq b := by
    have he := gram (x (0,0)) (x (0,1)) (x (0,2)) (x (1,0)) (x (1,1)) 0
    simpa [minorMass,area,side,trn,a,b,zeroRow,oneRow,det2,dotProduct,
      Fin.sum_univ_succ,lengthSq,ha.2.2,mul_pow,add_assoc,mul_add] using he
  have ht : (L-lengthSq a)*(L-lengthSq b) = ‖star a ⬝ᵥ b‖^2 := by
    unfold L
    linear_combination -hg - (1-tailMass x-smallRoot x)*hh - hm
  have hp : 0 ≤ (L-lengthSq a)*(L-lengthSq b) := ht.symm ▸ sq_nonneg _
  have hn : lengthSq a+lengthSq b ≤ L+L := by unfold L; linarith only [hs,hh]
  refine ⟨?_,?_,ht⟩
  · change lengthSq a ≤ L
    by_contra! h₁
    exact (mul_neg_of_neg_of_pos (sub_neg.mpr h₁) (by linarith only [hn,h₁] :
      0 < L-lengthSq b)).not_ge hp
  · change lengthSq b ≤ L
    by_contra! h₁
    exact (mul_neg_of_pos_of_neg (by linarith only [hn,h₁] : 0 < L-lengthSq a)
      (sub_neg.mpr h₁)).not_ge hp

end OrbitWeight
end OpenQuantumProblem15

end

/- OQP15.OrbitEnergy -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitWeight
open RankTwo
variable {x y : V}

theorem rotated_energy (U : Basis2) (x : V) (v : R3) :
    ‖star (line x (U.val 0)) ⬝ᵥ v‖^2+‖star (line x (U.val 1)) ⬝ᵥ v‖^2 =
    ‖star (zeroRow x) ⬝ᵥ v‖^2+‖star (oneRow x) ⬝ᵥ v‖^2 := by
  let z : V := fun i =>
    if i.1 = 0 then star v ⬝ᵥ zeroRow x else star v ⬝ᵥ oneRow x
  have he (a : R2) : star v ⬝ᵥ line x a = line z a 0 := by
    have hh : line x a=a 0 • zeroRow x+a 1 • oneRow x := rfl
    rw [hh,dotProduct_add,dotProduct_smul,dotProduct_smul]
    simp [line,z]
  rw [scalar_flip _ v,scalar_flip (line x (U.val 1)) v,scalar_flip (zeroRow x) v,
    scalar_flip (oneRow x) v,norm_star,norm_star,norm_star,norm_star,he,he,line_total]
  rfl

theorem upper_charge {C : ℝ} (hc : 0 < C) (h : Contact x y) (ha : Aligned x y)
    (hr : 0 < C^2-(1-tailMass x)*tailMass x-C*(1-tailMass x)/2)
    (U : Basis2) (v : R3) :
    let a := U.val 0
    let b := U.val 1
    (1+theta C x b)*‖star (line x a) ⬝ᵥ v‖^2+(1+theta C x a)*‖star (line x b) ⬝ᵥ v‖^2 ≤
      high C x a b*lengthSq v := by
  obtain ⟨B,h₀,_⟩ := swap_basis U
  have hp : 0 ≤ theta C x (U.val 0) := (inputs hc h ha hr U).spec.1
  have hq : 0 ≤ theta C x (U.val 1) := by rw [← h₀]; exact (inputs hc h ha hr B).spec.1
  obtain ⟨hl,hu,hg⟩ := row_measure h ha
  have hh := (rotated_energy U x v).trans_le (row_est (zeroRow x) (oneRow x) hl hu hg v)
  dsimp only [high,cost]
  linarith only [hh,mul_le_mul_of_nonneg_left (dot_est (line x (U.val 0)) v) hq,
    mul_le_mul_of_nonneg_left (dot_est (line x (U.val 1)) v) hp]

end OrbitWeight
end OpenQuantumProblem15

end

/- OQP15.OrbitBottom -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitWeight
open RankTwo
variable {x y : V}

theorem bottom {C : ℝ} (hc : 0 < C) (h : Contact x y) (ha : Aligned x y)
    (hr : 0 < C^2-(1-tailMass x)*tailMass x-C*(1-tailMass x)/2)
    (hn : tailMass x < 1) (U : Basis2) (v : R3) :
    let a := U.val 0
    let b := U.val 1
    (pay C x a b)⁻¹*‖star (line x a) ⬝ᵥ v‖^2+(pay C x b a)⁻¹*‖star (line x b) ⬝ᵥ v‖^2 ≤
      C*lengthSq v := by
  let a := U.val 0
  let b := U.val 1
  obtain ⟨B,h₀,_⟩ := swap_basis U
  have hp : 0 ≤ theta C x a := (inputs hc h ha hr U).spec.1
  have hq : 0 ≤ theta C x b := by unfold b; rw [← h₀]; exact (inputs hc h ha hr B).spec.1
  have hh : 0 < high C x a b := by
    unfold high
    linarith only [hn,(minor_spec h ha).2.1,mul_nonneg (cost_nn x b) hp,mul_nonneg (cost_nn x a) hq]
  have he := upper_charge hc h ha hr U v
  dsimp only [pay]
  rw [high_swap C x (U.val 0) (U.val 1)]
  simp only [inv_div]
  unfold a b at hh
  field_simp
  exact he

theorem P_test (x v : R3) : star v ⬝ᵥ P x *ᵥ v = ((‖star x ⬝ᵥ v‖^2:ℝ):ℂ) := by
  rw [P_act,dotProduct_smul,smul_eq_mul,scalar_flip v x,Complex.star_def,Complex.mul_conj',
    Complex.ofReal_pow]

end OrbitWeight
end OpenQuantumProblem15

end
