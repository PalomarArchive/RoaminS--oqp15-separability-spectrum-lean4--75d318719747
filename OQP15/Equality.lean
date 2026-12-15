module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.Ray

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.Pair

variable {N M : Type} [Fintype N] [Fintype M]

theorem common_axis (a b e : N → ℂ) (x y z : M → ℂ)
    (c : ℝ) (hc : 0 < c) (hs : 2*c^2=1) :
    Generated (c • (dyad (prod a x) + dyad (prod b y) + dyad (prod e z)) +
      (1/2:ℝ) • (dyad (prod a y + prod b x) + dyad (prod a z + prod e x))) := by
  have he : Complex.normSq (-1) ≤ c*(2*c) := by
    simp
    linarith
  have H := ((edge_generated a b y x (-1) c (2*c) hc.le (by positivity) he).add
    (edge_generated a e z x (-1) c (2*c) hc.le (by positivity) he)).scale (1/2) (by norm_num)
  simp only [edge,neg_smul,one_smul,sub_neg_eq_add] at H
  apply Eq.mp _ H
  congr 1
  module

theorem common_axis_support (a b e : N → ℂ) (x y z : M → ℂ)
    (c : ℝ) (hc : 0 < c) (hs : 2*c^2=1)
    {W : Matrix (N × M) (N × M) ℂ} (hw : Contact.PositiveProducts W) :
    0 ≤ (W * (c • (dyad (prod a x) + dyad (prod b y) + dyad (prod e z)) +
      (1/2:ℝ) • (dyad (prod a y + prod b x) + dyad (prod a z + prod e x)))).trace.re :=
  (common_axis a b e x y z c hc hs).test hw

end OpenQuantumProblem15.Pair

namespace OpenQuantumProblem15.Equality

theorem contact_masses (a b d c x y : ℝ) 
    (hs : 2*c^2=1) (ht : a+b+d=1) (hx : x^2 ≤ a*b)
    (hy : y^2 ≤ a*d) (he : x+y = -c) :
    a = 1/2 ∧ b = 1/4 ∧ d = 1/4 ∧ x = -c/2 ∧ y = -c/2 := by
  have h : (x+y)^2 = 1/2 := by rw [he]; nlinarith
  have k : a*(b+d) ≤ 1/4 := by
    rw [show b+d=1-a by linarith]
    nlinarith [sq_nonneg (a-1/2)]
  have heq : x=y := by
    nlinarith [sq_nonneg (x-y)]
  have ha' : a=1/2 := by
    rw [show b+d=1-a by linarith] at k
    nlinarith [congrArg (fun z : ℝ => a*z) ht]
  subst a
  refine ⟨rfl,?_,?_,?_,?_⟩ <;> nlinarith

theorem last_pair (a b x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : x^2+y^2 ≤ a^2) (h : a+b ≤ 1/4) (hz : 1/4+b ≤ x) :
    a = 1/4 ∧ b = 0 ∧ x = 1/4 ∧ y = 0 := by
  have e : x ≤ a := by nlinarith [sq_nonneg y]
  refine ⟨by linarith,by linarith,by linarith,?_⟩
  nlinarith [show x=a by linarith]

theorem unequal_prefix (x y a b c : ℝ) (hs : y ≤ x) (hy : 0 ≤ y)
    (ha : -(1/2:ℝ) ≤ a) (hb : -c ≤ a+b) :
    -(x-y)/2-c*y ≤ x*a+y*b := by
  linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hs),
    mul_le_mul_of_nonneg_left hb hy]

end OpenQuantumProblem15.Equality
