module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.CompressRotate

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Compress
open PurityContact Design
variable {n m : ℕ}

noncomputable def excess (H P : State n m) := total (H+P) - total H - total P

theorem piece_add (H P : State n m) (i j) :
    piece (H+P) i j = piece H i j + piece P i j := rfl

theorem eval_add (H P : State n m) (x) :
    eval (H+P) x = eval H x + eval P x := by
  simp only [eval,piece_add,smul_add,Finset.sum_add_distrib]

theorem def_add (A B : Matrix (Fin m) (Fin m) ℂ) :
    defect (A+B) (A+B) = defect A A + defect B B + 2 * defect A B := by
  simp only [defect,Matrix.add_mul,Matrix.mul_add,trace_add]
  rw [trace_mul_comm B A]
  ring

theorem mixed_integral (H P : State n m) :
    2 * (∑ a : Labels (Fin n), defect (eval H (z a)) (eval P (z a))) =
      (Fintype.card (Labels (Fin n)):ℂ) *
        (excess H P - 2 * ∑ i, defect (piece H i i) (piece P i i)) := by
  have ht := integral (H+P)
  simp only [eval_add,piece_add,def_add,Finset.sum_add_distrib,← Finset.mul_sum] at ht
  rw [integral,integral] at ht
  unfold excess
  linear_combination ht

theorem excess_pair (H P : State n m) :
    excess H P + excess (rev H) (rev P) = 4*(H.trace*P.trace - (H*P).trace) := by
  have he : rev (H+P) = rev H + rev P := rfl
  have ha := paired (H+P)
  rw [he,trace_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,trace_add,trace_add,trace_add,
    trace_mul_comm P H] at ha
  unfold excess
  linear_combination ha - paired H - paired P

def Good (H P : State n m) := ∀ x, 0 ≤ (defect (eval H x) (eval P x)).re

theorem excess_axis {H P : State n m} (h : Good H P) :
    2 * ∑ i, (defect (piece H i i) (piece P i i)).re ≤ (excess H P).re := by
  have hh := Finset.sum_nonneg (s:=Finset.univ) fun a : Labels (Fin n) => fun _ => h (z a)
  have he := congrArg Complex.re (mixed_integral H P)
  generalize hk : Fintype.card (Labels (Fin n)) = k at he
  norm_num [Complex.mul_re,Complex.re_sum] at he
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < Fintype.card (Labels (Fin n)) by positivity)
  rw [hk]
  linarith only [he,hh]

theorem good_axis {H P : State n m} (h : Good H P) (i : Fin n) :
    0 ≤ (defect (piece H i i) (piece P i i)).re := by
  simpa [eval,Pi.single_apply,ite_mul,mul_ite,ite_smul,apply_ite (star : ℂ → ℂ)]
    using h (Pi.single i (1:ℂ))

theorem excess_nonneg {H P : State n m} (h : Good H P) : 0 ≤ (excess H P).re :=
  (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => good_axis h i)).trans (excess_axis h)

theorem mixed_axis {H P : State n m} (h : Good H P) (g : Good (rev H) (rev P))
    (i : Fin n) :
    (defect (piece H i i) (piece P i i)).re ≤ 2*(H.trace*P.trace - (H*P).trace).re := by
  have hh := congrArg Complex.re (excess_pair H P)
  norm_num [Complex.mul_re] at hh ⊢
  have hi := Finset.single_le_sum (s:=Finset.univ)
    (f:=fun i => (defect (piece H i i) (piece P i i)).re)
    (fun j _ => good_axis h j) (Finset.mem_univ i)
  linarith only [hh,hi,excess_axis h,excess_nonneg g]

end Compress
end OpenQuantumProblem15
