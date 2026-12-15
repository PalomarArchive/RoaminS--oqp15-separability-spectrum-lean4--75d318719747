module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.Filter

@[expose] public section

open scoped Matrix ComplexOrder
open Matrix
namespace OpenQuantumProblem15.Dense

theorem bloch_square (a b d : ℝ) :
    (2*a*b)^2 ≤ 12*((a^2+a*d+d^2+b^2)/3)^2 := by
  have H : 0 ≤ (2*d+a)^2 * ((2*d+a)^2+6*a^2+8*b^2) := by positivity
  linarith only [H,sq_nonneg (3*a^2-4*b^2)]

theorem radial (n u x y : ℝ)
    (hu : x^2 = u) (h : 6*u-4*x*y+2*y^2 ≤ n) : 4*u ≤ n := by
  linarith [sq_nonneg (x-y)]

theorem leakage (c A B e C D : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hs : A+B=e) (h1 : c^2*C ≤ 3/2*A^2) (h2 : c^2*D ≤ 3/2*B^2) :
    c^2*(C+D) ≤ 3/2*e^2 := by
  subst e
  linarith [mul_nonneg ha hb]

variable {I J : Type} [Fintype I] [Fintype J]

noncomputable def mass (v : I → ℂ) : ℝ := (star v ⬝ᵥ v).re
noncomputable def form (M : Matrix I I ℂ) (v : I → ℂ) : ℝ :=
  (star v ⬝ᵥ M *ᵥ v).re
noncomputable def cross (B : Matrix I J ℂ) (v : I → ℂ) (w : J → ℂ) : ℝ :=
  (star v ⬝ᵥ B *ᵥ w).re

theorem mass_pos (v : I → ℂ) (h : v ≠ 0) : 0 < mass v := by
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h0
    exact h (funext h0)
  have he : mass v = ∑ j, Complex.normSq (v j) := by
    simp [mass,dotProduct,Complex.re_sum,Complex.normSq_apply]
  rw [he]
  exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
    ⟨i,Finset.mem_univ _,Complex.normSq_pos.mpr hi⟩

theorem eigen_row (A : Matrix I I ℂ) (B : Matrix I J ℂ)
    (v : I → ℂ) (w : J → ℂ) (a : ℝ)
    (h : A *ᵥ v + B *ᵥ w = (-a) • v) :
    form A v + cross B v w = -a * mass v := by
  have H := congrArg (fun u => (star v ⬝ᵥ u).re) h
  simpa [dotProduct_add,dotProduct_smul,Complex.real_smul,form,cross,mass] using H

theorem schur_scalar (a b l g u v x : ℝ)
    (hu : 0 < u) (hv : 0 ≤ v) (ha : b < a) (hb : l < a)
    (h1 : (a-b)*u ≤ -x) (h2 : (a-l)*v ≤ -x)
    (h3 : x^2 ≤ g*u*v) : (a-b)*(a-l) ≤ g := by
  have hp := mul_pos (sub_pos.mpr ha) hu
  have hpos : 0 < v := by
    by_contra! h
    have H := le_antisymm h hv
    subst v
    nlinarith
  apply le_of_mul_le_mul_right _ (mul_pos hu hpos)
  linarith only [h3,mul_le_mul h1 h2 (mul_nonneg (sub_nonneg.mpr hb.le) hv)
    (hp.le.trans h1)]

theorem schur (A : Matrix I I ℂ) (B : Matrix I J ℂ) (L : Matrix J J ℂ)
    (v : I → ℂ) (w : J → ℂ) (a b l g : ℝ)
    (hn : v ≠ 0 ∨ w ≠ 0) (ha : b < a) (hl : l < a)
    (hA : -b * mass v ≤ form A v) (hL : -l * mass w ≤ form L w)
    (hB : (cross B v w)^2 ≤ g * mass v * mass w)
    (he : A *ᵥ v + B *ᵥ w = (-a) • v)
    (hf : L *ᵥ w + Bᴴ *ᵥ v = (-a) • w) :
    (a-b)*(a-l) ≤ g := by
  have H := eigen_row _ _ _ _ _ he
  have K := eigen_row _ _ _ _ _ hf
  have hc : cross Bᴴ w v = cross B v w := by
    unfold cross
    rw [dotProduct_mulVec,vecMul_conjTranspose]
    simp [dotProduct,Complex.re_sum,Complex.mul_re,mul_comm]
  rw [hc] at K
  have hp : v ≠ 0 := by
    intro hv
    have hw := mass_pos w (hn.resolve_left (not_not.mpr hv))
    subst v
    have hx : cross B 0 w = 0 := by simp [cross]
    linarith [mul_pos (sub_pos.mpr hl) hw]
  have hw : 0 ≤ mass w := by
    by_cases hz : w = 0
    · simp [mass,hz]
    · exact (mass_pos w hz).le
  exact schur_scalar _ _ _ _ _ _ _ (mass_pos v hp) hw ha hl
    (by linarith) (by linarith) hB

end OpenQuantumProblem15.Dense
