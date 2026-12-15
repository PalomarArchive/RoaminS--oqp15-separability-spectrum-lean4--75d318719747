module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleParts

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {x y z : ℝ} {w : Idx → ℝ}
structure Near (x y z : ℝ) (w : Idx → ℝ) : Prop where
  hx : 0 ≤ x
  hy : 0 ≤ y
  hz : 0 ≤ z
  total : x+y+z=1
  mass : ∑ i, w i = 1
  near : ∀ i, |w i - bary x y z i| ≤ 1/100000

set_option maxHeartbeats 1500000 in
theorem Near.ranges (h : Near x y z w) (i : Idx) :
    (1379/10000 ≤ w i ∨ w i ≤ -(1379/10000)) ∧
    (w i ≤ 4134/10000 ∨ 5334/10000 ≤ w i) ∧ w i ≤ big x y z := by
  obtain ⟨a,b⟩ := i
  have he := abs_le.mp (h.near (a,b))
  have hx := h.hx
  have hy := h.hy
  have hz := h.hz
  have ht := h.total
  fin_cases a <;> fin_cases b <;>
    norm_num [big,bary,contactCornerW5,contactCornerV7,contactCornerV8] at he ⊢ <;>
    refine ⟨?_,?_,by linarith⟩ <;> (first | (left; linarith) | (right; linarith))

theorem Near.ceiling (h : Near x y z w) : big x y z ≤ 551/1000 := by
  norm_num [big,bary,contactCornerW5,contactCornerV7,contactCornerV8]
  linarith only [h.hx,h.hy,h.hz,h.total]

theorem Near.gap (h : Near x y z w) (i) :
    0 ≤ (w i - 4134/10000)*(w i - 5334/10000) := by
  rcases (h.ranges i).2.1 with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  exact mul_nonneg (by linarith) (by linarith)

theorem Near.floor (h : Near x y z w) (i) : (1379/10000)^2 ≤ w i ^2 := by
  rcases (h.ranges i).1 with h|h <;> nlinarith

end Triangle

end OpenQuantumProblem15
