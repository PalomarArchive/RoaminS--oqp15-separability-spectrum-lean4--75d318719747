module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.RankTwoContact
public import OQP15.SchmidtSwap

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitWeight

noncomputable def det2 (a b c d : ℂ) := a*d-b*c

theorem wedge (a b c d : ℂ) :
    ‖det2 a b c d‖^2 + ‖star a*c+star b*d‖^2 =
    (‖a‖^2+‖b‖^2)*(‖c‖^2+‖d‖^2) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,← Complex.mul_conj',
    Complex.star_def,det2,map_add,map_mul,map_sub,starRingEnd_self_apply]
  ring

theorem gram (a b c d e f : ℂ) :
    ‖det2 a b d e‖^2+‖det2 a c d f‖^2+‖det2 b c e f‖^2+
      ‖star a*d+star b*e+star c*f‖^2 =
      (‖a‖^2+‖b‖^2+‖c‖^2)*(‖d‖^2+‖e‖^2+‖f‖^2) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,← Complex.mul_conj',
    Complex.star_def,det2,map_add,map_mul,map_sub,starRingEnd_self_apply]
  ring

noncomputable def low (q d : ℝ) := q/2-Real.sqrt (q^2/4-d)

theorem low_spec {q d : ℝ} (hq : 0 ≤ q) (hd : 0 ≤ d) (hu : d ≤ q^2/4) :
    0 ≤ low q d ∧ low q d ≤ q/2 ∧ low q d*(q-low q d)=d := by
  have he := Real.sq_sqrt (sub_nonneg.mpr hu)
  unfold low
  refine ⟨sub_nonneg.mpr (le_of_sq_le_sq (by linarith) (by positivity)),
    sub_le_self _ (Real.sqrt_nonneg _),?_⟩
  linarith only [he]

end OrbitWeight

namespace RankTwo
open PurityContact OrbitWeight _root_.OpenQuantumProblem15.Maximal

noncomputable def trn (x : V) : V := fun i => x i.swap
noncomputable def tailMass (x : V) := ‖x (2,0)‖^2+‖x (2,2)‖^2
noncomputable def toe (x : V) := ‖x (2,2)‖^2
noncomputable def area (x : V) := ‖det2 (x (0,0)) (x (0,1)) (x (1,0)) (x (1,1))‖^2
noncomputable def side (x : V) := ‖x (0,1)‖^2+‖x (1,1)‖^2
noncomputable def minorMass (x : V) := area x + ‖x (0,2)‖^2*side (trn x)
noncomputable def smallRoot (x : V) := low (1-tailMass x) (minorMass x)
noncomputable def spread (y : V) := Real.sqrt (1/4-area y)

variable {x y : V}

theorem trn_inner (x y : V) : star (trn x) ⬝ᵥ trn y = star x ⬝ᵥ y :=
  (Equiv.prodComm _ _).sum_comp (fun i => star (x i)*y i)

theorem trn_area (x : V) : area (trn x) = area x := by
  simp [area,det2,trn,mul_comm]

theorem trn_aligned (h : Aligned x y) : Aligned (trn x) (trn y) :=
  ⟨fun i => ⟨(h.1 i).2,(h.1 i).1⟩,h.2.2,h.2.1⟩

theorem trn_contact (h : Contact x y) : Contact (trn x) (trn y) := by
  obtain ⟨W,hw,ht,hg⟩ := h.supporting
  refine ⟨⟨(trn_inner _ _).trans h.frame.le,(trn_inner _ _).trans h.frame.ri,
    (trn_inner _ _).trans h.frame.lr,(trn_inner _ _).trans h.frame.rl⟩,
    Compress.rev W,Compress.rev_bp hw,(Schmidt.rev_trace _).trans ht,?_⟩
  rw [← plane_eval,show proj (trn x)+proj (trn y)=Compress.rev (proj x+proj y) by rfl,
    ← Schmidt.rev_mul,Schmidt.rev_trace,plane_eval,hg]

theorem minor_spec (h : Contact x y) (ha : Aligned x y) :
    0 ≤ smallRoot x ∧ smallRoot x ≤ (1-tailMass x)/2 ∧
    smallRoot x*(1-tailMass x-smallRoot x)=minorMass x := by
  let a := ‖x (0,0)‖^2+‖x (0,1)‖^2+‖x (0,2)‖^2
  let b := ‖x (1,0)‖^2+‖x (1,1)‖^2
  have he : 1-tailMass x=a+b := by
    have hh := unit_sum h.frame.le
    rw [ha.2.1,ha.2.2,norm_zero] at hh
    unfold tailMass a b
    linarith
  have hd : minorMass x ≤ a*b := by
    have hh := gram (x (0,0)) (x (0,1)) (x (0,2)) (x (1,0)) (x (1,1)) 0
    simp [det2,mul_pow] at hh
    unfold minorMass side area a b det2
    simp only [trn,Prod.swap_prod_mk]
    linarith only [hh,sq_nonneg ‖(starRingEnd ℂ) (x (0,0))*x (1,0)+(starRingEnd ℂ) (x (0,1))*x (1,1)‖]
  apply low_spec
  · rw [he]; unfold a b; positivity
  · unfold minorMass side area; positivity
  · rw [he]
    linarith only [hd,sq_nonneg (a-b)]

theorem col_budget (h : Contact x y) (ha : Aligned x y) :
    (tailMass x-toe x)*side x ≤ smallRoot (trn x)*(1-tailMass (trn x)-smallRoot (trn x)) := by
  rw [(minor_spec (trn_contact h) (trn_aligned ha)).2.2]
  change (‖x (2,0)‖^2+‖x (2,2)‖^2-‖x (2,2)‖^2)*side x ≤
    area (trn x) + ‖x (2,0)‖^2*side x
  rw [add_sub_cancel_right]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem spread_bounds (h : Contact x y) (ha : Aligned x y) :
    0 ≤ spread y ∧ spread y ≤ 1/2 ∧ (spread y)^2 = 1/4-area y := by
  have hh := unit_sum h.frame.ri
  rw [(ha.1 0).1,(ha.1 0).2,(ha.1 1).1,(ha.1 1).2,(ha.1 2).1,norm_zero] at hh
  have hn : 0 ≤ area y := sq_nonneg _
  have hu : area y ≤ 1/4 := by
    have hw := wedge (y (0,0)) (y (0,1)) (y (1,0)) (y (1,1))
    have hg : ‖y (0,0)‖^2+‖y (0,1)‖^2=1-(‖y (1,0)‖^2+‖y (1,1)‖^2) := by linarith
    rw [hg] at hw
    unfold area
    linarith only [hw,sq_nonneg ‖star (y (0,0))*y (1,0)+star (y (0,1))*y (1,1)‖,
      sq_nonneg (1/2-(‖y (1,0)‖^2+‖y (1,1)‖^2))]
  have he : (spread y)^2 = 1/4-area y := Real.sq_sqrt (sub_nonneg.mpr hu)
  exact ⟨Real.sqrt_nonneg _,le_of_sq_le_sq (by linarith) (by norm_num),he⟩

end RankTwo
end OpenQuantumProblem15
