module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.OrbitTransfer
public import OQP15.PPTSufficiency
public import OQP15.Weighted

@[expose] public section

/- OQP15.OrbitTrace -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitWeight
open RankTwo NormalStep PurityContact Compress

theorem ppt_pay {W R : State 2 3} (hw : IsProductPositive W)
    (hr : R.PosSemidef) (hs : IsPPT R) : 0 ≤ (W*R).trace.re := by
  by_cases hn : R=0
  · simp [hn]
  have ht := hr.trace_nonneg
  have he : R.trace ≠ 0 := fun h => hn (hr.trace_eq_zero_iff.mp h)
  let t := R.trace.re
  have hp : 0 < t := by
    refine lt_of_le_of_ne (Complex.nonneg_iff.mp ht).1 ?_
    intro hh
    exact he (Complex.ext hh.symm (Complex.nonneg_iff.mp ht).2.symm)
  have hc : (t:ℂ)=R.trace := Complex.ext rfl (Complex.nonneg_iff.mp ht).2
  have ha : 0 ≤ ((t⁻¹:ℝ):ℂ) := by exact_mod_cast (inv_pos.mpr hp).le
  have hd : IsDensityMatrix (((t⁻¹:ℝ):ℂ) • R) := by
    refine ⟨hr.smul ha,?_⟩
    rw [trace_smul,smul_eq_mul,Complex.ofReal_inv,hc,inv_mul_cancel₀ he]
  have hh := no_detection hw (ppt_two_three _ hd (show IsPPT _ from
    (show (partialTranspose R).PosSemidef from hs).smul ha))
  rw [Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.re_ofReal_mul] at hh
  exact nonneg_of_mul_nonneg_right hh (inv_pos.mpr hp)

noncomputable def trunc (W : Mat) : State 2 3 :=
  W.submatrix (fun i => (i.1.castSucc,i.2)) (fun i => (i.1.castSucc,i.2))

noncomputable def join (a b c : R3) : V :=
  fun i => ![a,b,c] i.1 i.2

theorem zero_embed (W : Mat) (a b : R3) :
    form (trunc W) (pair a b) = form W (join a b 0) := by
  simp [form,dotProduct,mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,trunc,pair,join]

theorem trunc_bp {W : Mat} (hw : IsProductPositive W) : IsProductPositive (trunc W) := by
  refine ⟨hw.1.submatrix _,fun a b => ?_⟩
  have he : Pair.prod a b=pair (a 0 • b) (a 1 • b) := by
    funext ⟨i,j⟩
    fin_cases i <;> rfl
  change 0 ≤ (form (trunc W) (Pair.prod a b)).re
  rw [he,zero_embed]
  have hg : join (a 0 • b) (a 1 • b) 0=Pair.prod ![a 0,a 1,0] b := by
    funext ⟨i,j⟩
    fin_cases i <;> simp [join,Pair.prod]
  rw [hg]
  exact hw.2 _ _

theorem block_pay (W : Mat) (A B : Factor) :
    (trunc W*blocks A B).trace=(piece W 0 0*A).trace+(piece W 1 1*B).trace := by
  simp [Matrix.trace,Matrix.mul_apply,blocks,trunc,piece,Fintype.sum_prod_type,Fin.sum_univ_two]

theorem diagonal_pay (W : Mat) (i : Fin 3) (z : R3) :
    (W*Pair.dyad (Pair.prod (Pi.single i 1) z)).trace = (piece W i i*P z).trace := by
  simp [Matrix.trace,Matrix.mul_apply,P,piece,Pair.prod,Pair.dyad,vecMulVec_apply,
    Fintype.sum_prod_type,Pi.single_apply,ite_mul,mul_ite,apply_ite (star : ℂ → ℂ)]

end OrbitWeight
end OpenQuantumProblem15

end

/- OQP15.OrbitTriple -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitWeight
open RankTwo NormalStep PurityContact Compress

noncomputable def fee (W : Mat) (i : Fin 3) (z : R3) := (piece W i i*P z).trace.re

theorem dyad_trace {n : ℕ} (W : State n 3) (z : Vec n 3) :
    (W*Pair.dyad z).trace = form W z := by
  rw [Pair.dyad,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  rfl

theorem triple {W : Mat} (hw : IsProductPositive W) (x y z : R3)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 ≤ (form W (join x y z)).re+p/q*fee W 0 y+q/p*fee W 1 x+
      p*fee W 0 z+q*fee W 1 z+p⁻¹*fee W 2 x+q⁻¹*fee W 2 y := by
  let e (i : Fin 3) : R3 := Pi.single i 1
  have he : Pair.prod (e 0) x+Pair.prod (e 1) y+Pair.prod (e 2) z=join x y z := by
    funext ⟨i,j⟩
    fin_cases i <;> simp [join,Pair.prod,e]
  have hh := Pair.weighted_test (e 0) (e 1) (e 2) x y z (Real.sqrt p:ℂ) (Real.sqrt q:ℂ)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne')
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne') (bp_products hw)
  have h₀ (s : ℝ) (hs : 0 < s) : Complex.normSq (Real.sqrt s:ℂ) = s := by
    rw [Complex.normSq_ofReal,← sq,Real.sq_sqrt hs.le]
  rw [he,h₀ _ hp,h₀ _ hq] at hh
  simp only [e,Matrix.mul_add,Matrix.mul_smul,trace_add,trace_smul,Complex.add_re,
    Complex.real_smul,Complex.re_ofReal_mul,diagonal_pay,dyad_trace W (join x y z)] at hh
  exact hh

theorem sum_trace (W : Mat) : (piece W 0 0).trace.re+(piece W 1 1).trace.re+
    (piece W 2 2).trace.re = W.trace.re := by
  simp [Matrix.trace,piece,Fintype.sum_prod_type,Fin.sum_univ_succ,add_assoc]

end OrbitWeight
end OpenQuantumProblem15

end

/- OQP15.OrbitFees -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitWeight
open RankTwo NormalStep PurityContact Compress

theorem fee_bottom {W : Mat} (hw : IsProductPositive W) (x y : R3) {p q C : ℝ}
    (h : ∀ v : R3, p⁻¹*‖star x ⬝ᵥ v‖^2+q⁻¹*‖star y ⬝ᵥ v‖^2 ≤ C*lengthSq v) :
    p⁻¹*fee W 2 x+q⁻¹*fee W 2 y ≤ C*(piece W 2 2).trace.re := by
  obtain ⟨r,z,hz⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp (piece_pos hw 2)
  have he (v b : R3) : (vecMulVec v (star v)*P b).trace.re=‖star b ⬝ᵥ v‖^2 := by
    rw [trace_mul_comm,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,P_test,Complex.ofReal_re]
  have ht (v : R3) : (vecMulVec v (star v)).trace.re=lengthSq v := by
    rw [trace_vecMulVec,dotProduct_comm,ip_length,Complex.ofReal_re]
  unfold fee
  rw [hz]
  simp only [Matrix.sum_mul,trace_sum,Complex.re_sum,he,ht,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => h (z i)

theorem fee_top {W : Mat} (hw : IsProductPositive W)
    {E p q : ℝ} {x y : V} {a b : R2}
    (hr : (upper E p q x y a b).PosSemidef) (hs : IsPPT (upper E p q x y a b)) :
    0 ≤ E*(piece W 0 0).trace.re-p*fee W 0 (last x)-p/q*fee W 0 (line x b)+
      (E*(piece W 1 1).trace.re-q*fee W 1 (last x)-q/p*fee W 1 (line x a))+
      (form W (join (line y a) (line y b) 0)).re := by
  have hh := ppt_pay (trunc_bp hw) hr hs
  rw [upper,residual,Matrix.mul_add,trace_add,block_pay,dyad_trace,zero_embed] at hh
  simp only [noise,costBlock,base,add_zero,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,
    trace_sub,trace_smul,smul_eq_mul,Complex.add_re,Complex.sub_re,Complex.re_ofReal_mul] at hh
  exact hh

end OrbitWeight
end OpenQuantumProblem15

end

/- OQP15.OrbitFailure -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitWeight
open RankTwo NormalStep PurityContact Compress

noncomputable def lift (U : Basis2) : Factor :=
  fun i j => ![![U.val 0 0,U.val 0 1,0],![U.val 1 0,U.val 1 1,0],![0,0,1]] i j

theorem lift_unit (U : Basis2) : lift U ∈ unitaryGroup _ ℂ := by
  apply mem_unitaryGroup_iff.mpr
  have he (i j : Fin 2) : U.val i 0*star (U.val j 0)+U.val i 1*star (U.val j 1) =
      if i=j then 1 else 0 := by
    simpa [Matrix.mul_apply,Matrix.star_apply,Fin.sum_univ_two,Matrix.one_apply]
      using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j) (mem_unitaryGroup_iff.mp U.property)
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Matrix.star_apply,lift,Fin.sum_univ_succ]
  · exact he 0 0
  · exact he 0 1
  · exact he 1 0
  · exact he 1 1

theorem lift_vec (U : Basis2) (x : V) :
    (lift U ⊗ₖ (1:Factor)) *ᵥ x=join (line x (U.val 0)) (line x (U.val 1)) (last x) := by
  funext ⟨i,j⟩
  change Schmidt.mat ((lift U ⊗ₖ (1:Factor)) *ᵥ x) i j=_
  rw [Schmidt.mat_action,transpose_one,Matrix.mul_one]
  fin_cases i <;> simp [Matrix.mul_apply,Fin.sum_univ_succ,Schmidt.mat,line,last,lift,join]

theorem rotated {x y : V} (h : Contact x y) (ha : Aligned x y) (U : Basis2) :
    Contact (join (line x (U.val 0)) (line x (U.val 1)) (last x))
      (join (line y (U.val 0)) (line y (U.val 1)) 0) := by
  have hh := h.local_move (lift_unit U) (Submonoid.one_mem (unitaryGroup (Fin 3) ℂ))
  rw [lift_vec,lift_vec,show last y=0 from funext fun i => (ha.1 i).1] at hh
  exact hh

theorem failed {C E : ℝ} {x y : V}
    (hc : 0 < C) (h : Contact x y) (ha : Aligned x y)
    (hr : 0 < C^2-(1-tailMass x)*tailMass x-C*(1-tailMass x)/2)
    (hn : tailMass x < 1) (hg : C<E) (he : E<(Real.sqrt 2)⁻¹) :
    ∃ U : Basis2, ¬ Success (base E x (total y) (high C x (U.val 0) (U.val 1)/C))
      (line x (U.val 0)) (line y (U.val 0)) (line x (U.val 1)) (line y (U.val 1)) := by
  obtain ⟨U,hu,hp⟩ := chosen hc h ha hr hn hg
  refine ⟨U,fun hs => ?_⟩
  obtain ⟨W,hw,ht,hg'⟩ := (rotated h ha U).supporting
  have ha' := pay_positive hc h ha hr hn U
  obtain ⟨B,h₀,h₁⟩ := swap_basis U
  have hb' := pay_positive hc h ha hr hn B
  rw [h₀,h₁] at hb'
  have hu' := triple hw (line x (U.val 0)) (line x (U.val 1)) (last x) ha' hb'
  have hw' := fee_top hw hu (hp hs)
  have hc' := fee_bottom hw (line x (U.val 0)) (line x (U.val 1)) (bottom hc h ha hr hn U)
  have h₃ := (Complex.nonneg_iff.mp (piece_pos hw 2).trace_nonneg).1
  have h₄ := sum_trace W
  rw [ht,Complex.one_re] at h₄
  linarith only [hu',hw',hc',hg',mul_le_mul_of_nonneg_right hg.le h₃,he,
    congrArg (fun z : ℝ => E*z) h₄]

end OrbitWeight
end OpenQuantumProblem15

end
