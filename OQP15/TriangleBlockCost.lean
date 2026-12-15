module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleBlockNorm

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

open GurvitsBarnum GurvitsBarnum.Contr
variable {n m : ℕ} {W : State n m} {A X : Sq m}

noncomputable def blockTr (W : State n m) (i : Fin n) := (piece W i i).trace.re

theorem blockTr_pos (hw : IsProductPositive W) (i) : 0 ≤ blockTr W i :=
  (Complex.nonneg_iff.mp (piece_pos hw i).trace_nonneg).1

theorem blockTr_sum (W : State n m) : ∑ i, blockTr W i = W.trace.re := by
  simp [blockTr,Matrix.trace,piece,Complex.re_sum,Fintype.sum_prod_type]

theorem masked_bp (hw : IsProductPositive W) (f : Fin n → ℂ) (g : Fin m → ℂ) :
    IsProductPositive (masked W f g) := by
  constructor
  · ext i j : 2
    rw [conjTranspose_apply,masked,masked,star_mul,star_mul,star_star,hw.1.apply]
    ring
  intro x y
  change 0 ≤ (L (masked W f g) x y x y).re
  rw [mask_L]
  exact hw.2 _ _

theorem choi_pair (hm : 0 < m) (hw : IsProductPositive W) (hx : Bdd 1 X)
    {i j : Fin n} (hne : i ≠ j) :
    ((piece W i j * X).trace.re)^2 ≤ blockTr W i * blockTr W j := by
  apply Contact.discriminant
  intro s t
  let f := fun k => if k=i then s else -t
  let V := masked W (fun k => (f k:ℂ)) 1
  have he (k l) : matBlock V k l = ((f k*f l:ℝ):ℂ) • piece W k l := by
    ext a b : 2
    simp [V,masked,Pair.prod,piece]
    ring
  have hh := choi_bound hm (show IsProductPositive V from masked_bp hw _ _) hx j i
  change 2*(matBlock V i j*X).trace.re ≤
    (matBlock V j j * 1).trace.re + (matBlock V i i * 1).trace.re at hh
  rw [mul_one,mul_one,he,he,he,Matrix.smul_mul,trace_smul,trace_smul,trace_smul,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,Complex.re_ofReal_mul,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul] at hh
  simp only [f,ite_eq_right hne.symm,ite_eq_left rfl] at hh
  unfold blockTr
  linarith

theorem F2_piece (hm : 0 < m) (hw : IsProductPositive W) (i j) :
    F2 (piece W i j) ≤ blockTr W i * blockTr W j := by
  by_cases hn : i=j
  · subst j
    have hh := pos_defect (piece_pos hw i)
    have he := (piece_pos hw i).isHermitian
    have hi := (Complex.nonneg_iff.mp (piece_pos hw i).trace_nonneg).2.symm
    rw [defect,Complex.sub_re,Complex.mul_re,hi,mul_zero,sub_zero] at hh
    rw [← F2_trace,he.eq]
    exact sub_nonneg.mp hh
  obtain ⟨X,hx,he⟩ := dual_frob (A:=piece W i j)
  rw [← he]
  exact choi_pair hm hw hx hn

end Triangle

end OpenQuantumProblem15
