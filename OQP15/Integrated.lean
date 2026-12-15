module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.Design

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.Design

variable {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

noncomputable def marginal (K : Matrix (n × m) (n × m) ℂ) : Matrix m m ℂ :=
  fun i j => ∑ a, K (a,i) (a,j)

noncomputable def mix (K : Matrix (n × m) (n × m) ℂ) :=
  K + (1 : Matrix n n ℂ) ⊗ₖ marginal K

noncomputable def pull (v : n × m → ℂ) (a : Labels n) (i : m) : ℂ :=
  ∑ k, star (z a k) * v (k,i)

omit [Fintype m] [DecidableEq m] in
theorem integrate (v : n × m → ℂ) (i j : n) (u w : m) :
    (∑ a : Labels n, z a i * star (z a j) * (pull v a u * star (pull v a w))) =
    (Fintype.card (Labels n) : ℂ) *
      (v (i,u) * star (v (j,w)) +
        (if i=j then (∑ k, v (k,u) * star (v (k,w))) - v (i,u) * star (v (i,w)) else 0)) := by
  let f (k l : n) := v (k,u) * star (v (l,w))
  have aux (a : Labels n) :
      z a i * star (z a j) * (pull v a u * star (pull v a w)) =
        ∑ k, ∑ l, mon i j k l a * f k l := by
    simp only [pull,star_sum,star_mul,star_star,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    unfold mon f
    ring
  have E : (∑ a, ∑ k, ∑ l, mon i j k l a * f k l) =
      ∑ k, ∑ l, (∑ a, mon i j k l a) * f k l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
  simp only [aux,E,flip,sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  by_cases hij : i=j
  · subst j
    simp [ite_and,ite_mul,Finset.sum_ite_irrel,← Finset.mul_sum,f]
  · simp [hij,ite_and,ite_mul,Finset.sum_ite_irrel,f]

theorem mix_pure (v : n × m → ℂ) :
    GurvitsBarnum.IsSeparable (mix (vecMulVec v (star v))) := by
  let r : ℝ := Fintype.card (Labels n)
  have hr : 0 < r := by unfold r; positivity
  let B (i : n) := GurvitsBarnum.prodRankOne (Pi.single i (1:ℂ)) (fun k : m => v (i,k))
  let A (a : Labels n) := GurvitsBarnum.prodRankOne (z a) (pull v a)
  have eq : r • mix (vecMulVec v (star v)) = (∑ a, A a) + r • (∑ i, B i) := by
    ext ⟨i,u⟩ ⟨j,w⟩
    simp only [mix,Matrix.smul_apply,Matrix.add_apply,Matrix.sum_apply,A,B,
      GurvitsBarnum.prodRankOne,kronecker_apply,vecMulVec_apply,Pi.star_apply,marginal,
      Matrix.one_apply,Complex.real_smul,integrate]
    by_cases h : i=j
    · subst j
      simp [Pi.single_apply,ite_mul,mul_ite,r]
      ring
    · simp [Pi.single_apply,h,ite_mul,mul_ite,r]
  have h : GurvitsBarnum.IsSeparable (r • mix (vecMulVec v (star v))) := by
    rw [eq]
    exact (GurvitsBarnum.isSeparable_sum' _ (f := A) fun i _ =>
      GurvitsBarnum.isSeparable_prodRankOne _ _).add
      ((GurvitsBarnum.isSeparable_sum' _ (f := B) fun i _ =>
      GurvitsBarnum.isSeparable_prodRankOne _ _).smul_nonneg hr.le)
  simpa only [smul_smul,inv_mul_cancel₀ hr.ne',one_smul] using h.smul_nonneg (inv_nonneg.mpr hr.le)

theorem mix_psd {K : Matrix (n × m) (n × m) ℂ} (h : K.PosSemidef) :
    GurvitsBarnum.IsSeparable (mix K) := by
  obtain ⟨r,v,rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp h
  have e : mix (∑ i, vecMulVec (v i) (star (v i))) =
      ∑ i, mix (vecMulVec (v i) (star (v i))) := by
    ext ⟨i,u⟩ ⟨j,w⟩
    simp only [mix,Matrix.add_apply,Matrix.sum_apply,kronecker_apply,marginal,
      Finset.sum_add_distrib,← Finset.mul_sum]
    rw [Finset.sum_comm (f := fun a k => vecMulVec (v k) (star (v k)) (a,u) (a,w))]
  rw [e]
  exact GurvitsBarnum.isSeparable_sum' _ fun i _ => mix_pure _

end OpenQuantumProblem15.Design
