module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.RankTwoProjection
public import OQP15.GapDensity

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace RankTwo
open PurityContact _root_.OpenQuantumProblem15.Maximal OrbitVariation

def Bound : Prop := ∀ W : Mat, IsProductPositive W → W.trace = 1 →
  ∀ x y : V, Frame x y →
  -(Real.sqrt 2)⁻¹ ≤ (form W x).re + (form W y).re

noncomputable def state (P : Mat) (t : ℝ) :=
  (((9+2*t:ℝ):ℂ)⁻¹) • (1 + (t:ℂ) • P)

def Absolute : Prop := ∀ P : Mat, P.IsHermitian → P*P=P → P.trace=2 →
    ∀ t : ℝ, 0 ≤ t → t ≤ Real.sqrt 2 → IsAbsolutelySeparable (state P t)

theorem density {P : Mat} (hh : P.IsHermitian) (hs : P*P=P) (ht : P.trace=2)
    {t : ℝ} (h : 0 ≤ t) : IsDensityMatrix (state P t) := by
  have hp : 0 < 9 + 2*t := by positivity
  have hz : ((9+2*t:ℝ):ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  constructor
  · exact (Matrix.PosSemidef.one.add ((projection_pos hh hs).smul
      (show (0:ℂ) ≤ (t:ℂ) by exact_mod_cast h))).smul
      (show (0:ℂ) ≤ ((9+2*t:ℝ):ℂ)⁻¹ by exact_mod_cast (inv_pos.mpr hp).le)
  · rw [state,trace_smul,trace_add,trace_smul,ht,trace_one,smul_eq_mul,smul_eq_mul]
    convert inv_mul_cancel₀ hz using 2
    norm_num [Fintype.card_prod]
    ring

theorem expectation (W : Mat) (ht : W.trace = 1) (x y : V) (t : ℝ) :
    (W * state (proj x + proj y) t).trace.re =
      (9+2*t)⁻¹ * (1+t*((form W x).re+(form W y).re)) := by
  have aux (z : V) : (W * proj z).trace = form W z := by
    rw [proj,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
    rfl
  simp only [state,Matrix.mul_smul,mul_add,mul_one,trace_smul,trace_add,ht,aux,
    smul_eq_mul,← Complex.ofReal_inv,Complex.re_ofReal_mul,Complex.add_re,Complex.ofReal_re]

theorem bound_of_absolute (h : Absolute) : Bound := by
  intro W hw ht x y hf
  obtain ⟨hh,hs,htr⟩ := plane_projection hf
  have he := h _ hh hs htr (Real.sqrt 2) (by positivity) le_rfl 1 (Submonoid.one_mem _)
  rw [one_mul,star_one,mul_one] at he
  have hp := no_detection hw he
  rw [expectation W ht] at hp
  have hu : 0 < Real.sqrt 2 := by positivity
  have hv := nonneg_of_mul_nonneg_right hp (by positivity : 0 < (9+2*Real.sqrt 2)⁻¹)
  apply le_of_mul_le_mul_left _ hu
  rw [mul_neg,mul_inv_cancel₀ hu.ne']
  linarith

theorem absolute_of_bound (h : Bound) : Absolute := by
  intro P hh hs ht t h0 h1 U hU
  by_contra hn
  obtain ⟨W,hw,htw,hd⟩ := separate (by decide : 0 < 3) (by decide : 0 < 3)
    (Bridge.isDensityMatrix_conj (density hh hs ht h0) hU) hn
  obtain ⟨x,y,hf,rfl⟩ := split_projection hh hs ht
  have hm : U * state (proj x + proj y) t * star U =
      state (proj (U *ᵥ x) + proj (U *ᵥ y)) t := by
    simp only [state,Matrix.mul_smul,Matrix.smul_mul,mul_add,add_mul,mul_one,
      mem_unitaryGroup_iff.mp hU,proj_conj]
  have hw1 := full_trace hw.1 htw
  rw [hm,expectation W hw1] at hd
  have hf' : Frame (U *ᵥ x) (U *ᵥ y) :=
    ⟨(move_inner hU _ _).trans hf.le,(move_inner hU _ _).trans hf.ri,
      (move_inner hU _ _).trans hf.lr,(move_inner hU _ _).trans hf.rl⟩
  have hu : 0 < Real.sqrt 2 := by positivity
  have hi := mul_le_mul_of_nonneg_right h1 (inv_pos.mpr hu).le
  rw [mul_inv_cancel₀ hu.ne'] at hi
  exact hd.not_ge (mul_nonneg (by positivity) (by
    linarith only [hi,mul_le_mul_of_nonneg_left (h W hw hw1 _ _ hf') h0]))

theorem duality : Bound ↔ Absolute := ⟨absolute_of_bound,bound_of_absolute⟩

end RankTwo
end OpenQuantumProblem15
