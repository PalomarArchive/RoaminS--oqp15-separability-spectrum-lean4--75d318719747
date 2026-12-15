module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.OrbitFailure

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitWeight
open RankTwo PurityContact Compress

theorem balanced_y {x y : V} (h : Contact x y) (ha : Aligned x y) :
    ∃ U : Basis2, cost y (U.val 0)=1/2 ∧ cost y (U.val 1)=1/2 := by
  let f : Basis2 → ℂ := fun U => ((cost y (U.val 0)-cost y (U.val 1):ℝ):ℂ)
  have hc : Continuous f := Complex.continuous_ofReal.comp
    (((continuous_cost y).comp (row_cts 0)).sub ((continuous_cost y).comp (row_cts 1)))
  obtain ⟨U,hu⟩ := balance f hc (by
    intro U V a b ha hb hl hr
    unfold f cost
    rw [hl,hr,line_smul,line_smul,unit_length _ ha,unit_length _ hb,
      ← Complex.ofReal_neg,neg_sub])
  have he := Complex.ofReal_eq_zero.mp hu
  have ht := unit_sum h.frame.ri
  rw [(ha.1 0).1,(ha.1 1).1,(ha.1 2).1,norm_zero] at ht
  have hs : cost y (U.val 0)+cost y (U.val 1)=1 := by
    unfold cost
    rw [line_pair]
    unfold width
    linarith only [ht]
  exact ⟨U,by linarith only [he,hs],by linarith only [he,hs]⟩

theorem fee_one {W : Mat} (hw : IsProductPositive W) (i : Fin 3)
    {z : R3} (hz : lengthSq z=1/2) : fee W i z ≤ (piece W i i).trace.re/2 := by
  obtain ⟨r,v,hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp (piece_pos hw i)
  have he (u : R3) : (vecMulVec u (star u)*P z).trace.re=‖star z ⬝ᵥ u‖^2 := by
    rw [trace_mul_comm,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,P_test,Complex.ofReal_re]
  have ht (u : R3) : (vecMulVec u (star u)).trace.re=lengthSq u := by
    rw [trace_vecMulVec,dotProduct_comm,ip_length,Complex.ofReal_re]
  unfold fee
  rw [hv]
  simp only [Matrix.sum_mul,trace_sum,Complex.re_sum,he,ht,Finset.sum_div]
  refine Finset.sum_le_sum fun j _ => ?_
  have hh := dot_est z (v j)
  rw [hz] at hh
  linarith

theorem one_pair {W : Mat} (hw : IsProductPositive W) (a b : R3) :
    0 ≤ (form W (join a b 0)).re+fee W 0 b+fee W 1 a := by
  let e (i : Fin 3) : R3 := Pi.single i 1
  have hg := (Pair.tile_generated (e 0) (e 1) a (-b)).test (bp_products hw)
  have hu : Pair.prod (e 0) a-Pair.prod (e 1) (-b)=join a b 0 := by
    funext ⟨i,j⟩
    fin_cases i <;> simp [e,Pair.prod,join]
  have hh : Pair.dyad (Pair.prod (e 0) (-b)) = Pair.dyad (Pair.prod (e 0) b) := by
    ext i j : 2
    simp [Pair.dyad,vecMulVec_apply,Pair.prod]
  rw [Pair.tile,hu,hh,Matrix.mul_add,Matrix.mul_add,trace_add,trace_add,
    dyad_trace,diagonal_pay,diagonal_pay,Complex.add_re,Complex.add_re] at hg
  exact hg

theorem nonzero_mass {x y : V} (h : Contact x y) (ha : Aligned x y) :
    tailMass x < 1 := by
  by_contra! h₁
  obtain ⟨U,hu,hv⟩ := balanced_y h ha
  have hm := cost_sum h ha U
  have hz (a : R2) (hn : cost x a ≤ 0) : line x a=0 := by
    change lengthSq (line x a) ≤ 0 at hn
    have hh := length_pos (line x a)
    have he := ip_length (line x a)
    rw [le_antisymm hn hh,Complex.ofReal_zero] at he
    exact (NormalStep.ip_self _).mp he
  have h₀ := cost_nn x (U.val 0)
  have h₂ := cost_nn x (U.val 1)
  obtain ⟨W,hw,ht,hg⟩ := (rotated h ha U).supporting
  rw [hz (U.val 0) (by linarith only [hm,h₁,h₂]),hz (U.val 1) (by linarith only [hm,h₁,h₀])] at hg
  have hp : 0 ≤ (form W (join 0 0 (last x))).re := by
    rw [show join 0 0 (last x) = Pair.prod ![0,0,1] (last x) by
      funext ⟨i,j⟩; fin_cases i <;> simp [join,Pair.prod]]
    exact hw.2 _ _
  have hs := sum_trace W
  rw [ht,Complex.one_re] at hs
  have he : 1/2 < (Real.sqrt 2)⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) (by positivity)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [he,hg,hp,hs,one_pair hw (line y (U.val 0)) (line y (U.val 1)),
    fee_one hw 0 (z:=line y (U.val 1)) hv,fee_one hw 1 (z:=line y (U.val 0)) hu,
    (Complex.nonneg_iff.mp (piece_pos hw 2).trace_nonneg).1]

end OrbitWeight
end OpenQuantumProblem15
