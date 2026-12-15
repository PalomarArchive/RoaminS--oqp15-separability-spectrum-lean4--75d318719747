module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.OrbitSolve
public import OQP15.OrbitBottom

@[expose] public section

/- OQP15.OrbitCharges -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitWeight

theorem charges {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {r s b : ℂ} (hr : r = ((p/q:ℝ):ℂ)*b) (hs : s=((q/p:ℝ):ℂ)*b) :
    q/p*‖r‖^2+p/q*‖s‖^2 ≤ ‖r+s‖^2/2 := by
  rw [hr,hs,← add_mul,← Complex.ofReal_add,norm_mul,norm_mul,norm_mul,
    Complex.norm_real,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,mul_pow,
    sq_abs,sq_abs,sq_abs]
  have he : 2 ≤ p/q+q/p := by field_simp; nlinarith [sq_nonneg (p-q)]
  have hh : q/p*(p/q)=1 := by field_simp
  have ha : q/p*((p/q)^2*‖b‖^2)+p/q*((q/p)^2*‖b‖^2) = (p/q+q/p)*‖b‖^2 := by
    linear_combination ((p/q+q/p)*‖b‖^2)*hh
  rw [ha]
  linarith only [mul_le_mul_of_nonneg_right he
    (mul_nonneg (show 0 ≤ p/q+q/p by positivity) (sq_nonneg ‖b‖))]

end OrbitWeight
end OpenQuantumProblem15

end

/- OQP15.OrbitGroup -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitWeight
open RankTwo

noncomputable def val (A : Factor) (x : R3) := (star x ⬝ᵥ A *ᵥ x).re

def Success (A : Factor) (x y z w : R3) : Prop :=
  ∀ u v : R3, ‖star y ⬝ᵥ u+star w ⬝ᵥ v‖^2+‖star x ⬝ᵥ u+star z ⬝ᵥ v‖^2/2 ≤ val A u+val A v

noncomputable def costBlock (A : Factor) (r : ℝ) (x : R3) :=
  A-(r:ℂ) • P x

theorem cost_val (A : Factor) (r : ℝ) (x v : R3) :
    val (costBlock A r x) v=val A v-r*‖star x ⬝ᵥ v‖^2 := by
  rw [val,costBlock,sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,P_test,← Complex.ofReal_mul,Complex.sub_re,Complex.ofReal_re]
  rfl

theorem group_pair {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {A B D : Factor} {x y z w u v : R3} {b : ℂ}
    (h : Success D x y z w)
    (ha : val D u ≤ val A u) (hb : val D v ≤ val B v)
    (hu : costBlock A (q/p) x *ᵥ u=y) (hv : costBlock B (p/q) z *ᵥ v=w)
    (hr : star x ⬝ᵥ u=((p/q:ℝ):ℂ)*b) (hs : star z ⬝ᵥ v=((q/p:ℝ):ℂ)*b) :
    val (costBlock A (q/p) x) u + val (costBlock B (p/q) z) v ≤ 1 := by
  let t := star y ⬝ᵥ u+star w ⬝ᵥ v
  have he : val (costBlock A (q/p) x) u + val (costBlock B (p/q) z) v=t.re := by
    rw [val,val,hu,hv,scalar_flip u y,scalar_flip v w,Complex.star_def,Complex.conj_re,
      Complex.conj_re]
    rfl
  rw [he]
  have ht : ‖t‖^2 ≤ t.re := by
    rw [cost_val,cost_val] at he
    unfold t at he ⊢
    linarith only [he,ha,hb,h u v,charges hp hq hr hs]
  nlinarith only [ht,Complex.re_le_norm t,sq_nonneg (‖t‖-1)]

end OrbitWeight
end OpenQuantumProblem15

end
