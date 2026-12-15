module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.RankTwoCanonical
public import OQP15.CompressRotate

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace RankTwo
open PurityContact _root_.OpenQuantumProblem15.Maximal OrbitVariation

theorem annihilator (v : V) :
    ∃ a b : Fin 3 → ℂ, Pair.prod a b ≠ 0 ∧
      form (partialTranspose (proj v)) (Pair.prod a b) = 0 := by
  let a : Fin 3 → ℂ := ![1,0,0]
  have hh : ∃ b : Fin 3 → ℂ, b ≠ 0 ∧ star v ⬝ᵥ Pair.prod a b = 0 := by
    by_cases h : v (0,0)=0
    · exact ⟨![1,0,0],fun hz => by simpa using congrFun hz 0,
        by simp [a,Pair.prod,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_succ,h]⟩
    refine ⟨![star (v (0,1)),-star (v (0,0)),0],fun hz => ?_,?_⟩
    · simpa [h] using congrFun hz 1
    · simp [a,Pair.prod,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_succ]
      ring
  obtain ⟨b,hb,he⟩ := hh
  refine ⟨a,star b,?_,?_⟩
  · intro hn
    apply hb
    funext j
    simpa [a,Pair.prod] using congrFun hn (0,j)
  · rw [form,pt_product,star_star,proj,dyad_vec,he,zero_smul,dotProduct_zero]

noncomputable def inward (W : Mat) (t s : ℝ) : Mat :=
  (t:ℂ) • W+(s:ℂ) • (1 : Mat)

theorem eval_inward (W : Mat) (t s : ℝ) (x : V) :
    (form (inward W t s) x).re = t*(form W x).re+s*(star x ⬝ᵥ x).re := by
  rw [form,inward,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec,dotProduct_add,
    dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,Complex.add_re,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  rfl

theorem bound_of_classification (h : Classification) : Bound := by
  intro W hw ht x y hf
  by_contra! hbad
  let a := (form W x).re+(form W y).re
  let c := (Real.sqrt 2)⁻¹
  have hc : 0 < c := by unfold c; positivity
  change a < -c at hbad
  let t := (2+9*c)/(2-9*a)
  let s := (-c-a)/(2-9*a)
  have hd : 0 < 2-9*a := by linarith
  have ht' : 0 < t := by unfold t; positivity
  have hs : 0 < s := div_pos (by linarith) hd
  have he : t+9*s=1 := by unfold t s; field_simp; ring
  have hg : t*a+2*s= -c := by unfold t s; field_simp; ring
  have htrace : (inward W t s).trace=1 := by
    rw [inward,trace_add,trace_smul,trace_smul,ht,trace_one,smul_eq_mul,smul_eq_mul]
    norm_num
    have h₁ := congrArg Complex.ofReal (show t+s*9=1 by linarith)
    norm_num at h₁
    exact h₁
  have hpos (u v : Fin 3 → ℂ) : s*(star (Pair.prod u v) ⬝ᵥ Pair.prod u v).re ≤
      (form (inward W t s) (Pair.prod u v)).re := by
    rw [eval_inward]
    exact le_add_of_nonneg_left (mul_nonneg ht'.le (hw.2 u v))
  have hp : IsProductPositive (inward W t s) := by
    constructor
    · rw [IsHermitian,inward,conjTranspose_add,conjTranspose_smul,conjTranspose_smul,
        hw.1.eq,conjTranspose_one]
      simp
    · intro u v
      refine le_trans ?_ (hpos u v)
      rw [mass,Complex.ofReal_re]
      positivity
  have hsum : (form (inward W t s) x).re+(form (inward W t s) y).re= -c := by
    rw [eval_inward,eval_inward,hf.le,hf.ri,Complex.one_re]
    unfold a at hg
    linarith
  obtain ⟨z,_,hz⟩ := h _ hp htrace x y hf hsum
  obtain ⟨u,v,hn,h₀⟩ := annihilator z
  have hh := hpos u v
  rw [hz,h₀,Complex.zero_re,mass,Complex.ofReal_re] at hh
  exact not_lt.mpr hh (mul_pos hs (Bridge.sum_norm_sq_pos hn))

end RankTwo
end OpenQuantumProblem15
