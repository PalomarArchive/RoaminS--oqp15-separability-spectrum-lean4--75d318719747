module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.Edges
public import OQP15.Filter

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.Pair

variable {N M : Type} [Fintype N] [Fintype M]

theorem Generated.test {R W : Matrix (N × M) (N × M) ℂ}
    (h : Generated R) (hw : Contact.PositiveProducts W) :
    0 ≤ (W * R).trace.re := by
  obtain ⟨r,p,a,b,hp,ha,hb,rfl⟩ := h
  simp only [Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [Matrix.mul_smul,Matrix.trace_smul]
  simpa [Complex.real_smul] using mul_nonneg (hp i) (hw _ _ (ha i).1 (hb i).1)

theorem schmidt_two (a b : N → ℂ) (c d : M → ℂ)
    (s t : ℝ) (hs : 0 < s) (ht : 0 ≤ t) (hn : s^2+t^2=1) :
    Generated ((2 : ℝ) • dyad ((s:ℂ) • prod a c + (t:ℂ) • prod b d) +
      dyad (prod a d) + dyad (prod b c)) := by
  let z : ℂ := -↑(t/s)
  have he : Complex.normSq z ≤ (t/s)*(t/s) := by
    simp [z,Complex.normSq_ofReal,div_mul_div_comm]
  have hi := edge_generated a b c d z (t/s) (t/s) (by positivity) (by positivity) he
  have K := hi.scale (2*s^2) (by positivity)
  have hr : 0 ≤ 1-2*s*t := by nlinarith [sq_nonneg (s-t)]
  have hp := (atom a d).scale _ hr
  have hq := (atom b c).scale _ hr
  have hz : (s:ℂ) • (prod a c - z • prod b d) =
      (s:ℂ) • prod a c + (t:ℂ) • prod b d := by
    rw [smul_sub,smul_smul,show (s:ℂ)*z = -(t:ℂ) by
      simp only [z,Complex.ofReal_div,mul_neg]
      rw [mul_div_cancel₀ _ (by exact_mod_cast hs.ne')],neg_smul,sub_neg_eq_add]
  rw [← hz,dyad_scale,Complex.normSq_ofReal,← pow_two,smul_smul]
  have ht' : 2*s^2*(t/s) = 2*s*t := by field_simp
  have H := (K.add hp).add hq
  unfold edge at H
  simp only [smul_add,smul_smul,ht'] at H
  apply Eq.mp _ H
  congr 1
  module

theorem rank_two_test (a b : N → ℂ) (c d : M → ℂ)
    (s t : ℝ) (hs : 0 < s) (ht : 0 ≤ t) (hn : s^2+t^2=1)
    {W : Matrix (N × M) (N × M) ℂ} (hw : Contact.PositiveProducts W) :
    0 ≤ (W * ((2 : ℝ) • dyad ((s:ℂ) • prod a c + (t:ℂ) • prod b d) +
      dyad (prod a d) + dyad (prod b c) + dyad (prod a c) + dyad (prod b d))).trace.re :=
  (((schmidt_two a b c d s t hs ht hn).add (atom a c)).add (atom b d)).test hw

end OpenQuantumProblem15.Pair
