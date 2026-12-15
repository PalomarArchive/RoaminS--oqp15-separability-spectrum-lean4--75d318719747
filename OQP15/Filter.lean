module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.Contact

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.Contact

variable {N M : Type} [Fintype N] [Fintype M]

def PositiveProducts (W : Matrix (N × M) (N × M) ℂ) : Prop :=
  ∀ (A : Matrix N N ℂ) (B : Matrix M M ℂ), A.PosSemidef → B.PosSemidef →
    0 ≤ (W * (A ⊗ₖ B)).trace.re

theorem filtered {W R : Matrix (N × M) (N × M) ℂ}
    (hw : PositiveProducts W) (hr : IsSeparable R)
    (L : Matrix N N ℂ) (T : Matrix M M ℂ) :
    0 ≤ (W * ((L ⊗ₖ T) * R * (L ⊗ₖ T)ᴴ)).trace.re := by
  obtain ⟨r,p,a,b,hp,_,ha,hb,rfl⟩ := hr
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,
    ← Matrix.mul_kronecker_mul,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul]
  simpa [Complex.real_smul] using mul_nonneg (hp i) (hw _ _
    ((ha i).1.mul_mul_conjTranspose_same L) ((hb i).1.mul_mul_conjTranspose_same T))

theorem discriminant (a b c : ℝ) (h : ∀ s t : ℝ, 0 ≤ s^2*a+2*s*t*b+t^2*c) :
    b^2 ≤ a*c := by
  have ha : 0 ≤ a := by simpa using h 1 0
  rcases ha.eq_or_lt with he|he
  · subst a
    have H := h (-(c+1)) (2*b)
    nlinarith
  · by_contra! h0
    linarith only [h (-b) a,mul_pos he (sub_pos.mpr h0)]

theorem matrix_discriminant [DecidableEq N] (W R H : Matrix N N ℂ)
    (hw : W.IsHermitian) (hr : R.IsHermitian)
    (h : ∀ s t : ℝ, 0 ≤ (W * ((s • (1 : Matrix N N ℂ) + t • H) * R *
      (s • (1 : Matrix N N ℂ) + t • H)ᴴ)).trace.re) :
    (W*(H*R)).trace.re^2 ≤ (W*R).trace.re * (W*(H*R*Hᴴ)).trace.re := by
  have he : (W*(R*Hᴴ)).trace.re = (W*(H*R)).trace.re := by
    have E := Matrix.trace_conjTranspose (W*(H*R))
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hw.eq,hr.eq,
      Matrix.trace_mul_comm] at E
    simpa using congrArg Complex.re E
  apply discriminant
  intro s t
  specialize h s t
  simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,star_trivial,
    Matrix.conjTranspose_one,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,Matrix.trace_add,Matrix.trace_smul,
    Complex.real_smul,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,he] at h
  linarith only [h]

theorem left_bound [DecidableEq N] [DecidableEq M] {W R : Matrix (N × M) (N × M) ℂ}
    (hw : PositiveProducts W) (hw' : W.IsHermitian) (hr : IsSeparable R)
    (L : Matrix N N ℂ) :
    (W*((L ⊗ₖ (1 : Matrix M M ℂ))*R)).trace.re^2 ≤
      (W*R).trace.re * (W*((L ⊗ₖ (1 : Matrix M M ℂ))*R*(L ⊗ₖ (1 : Matrix M M ℂ))ᴴ)).trace.re := by
  apply matrix_discriminant _ _ _ hw' hr.positive.isHermitian
  intro s t
  have ht := filtered hw hr (s • (1 : Matrix N N ℂ) + t • L) (1 : Matrix M M ℂ)
  rwa [Matrix.add_kronecker,Matrix.smul_kronecker,Matrix.smul_kronecker,
    Matrix.one_kronecker_one] at ht

theorem right_bound [DecidableEq N] [DecidableEq M] {W R : Matrix (N × M) (N × M) ℂ}
    (hw : PositiveProducts W) (hw' : W.IsHermitian) (hr : IsSeparable R)
    (L : Matrix M M ℂ) :
    (W*(((1 : Matrix N N ℂ) ⊗ₖ L)*R)).trace.re^2 ≤
      (W*R).trace.re * (W*(((1 : Matrix N N ℂ) ⊗ₖ L)*R*((1 : Matrix N N ℂ) ⊗ₖ L)ᴴ)).trace.re := by
  apply matrix_discriminant _ _ _ hw' hr.positive.isHermitian
  intro s t
  have ht := filtered hw hr (1 : Matrix N N ℂ) (s • (1 : Matrix M M ℂ) + t • L)
  rwa [Matrix.kronecker_add,Matrix.kronecker_smul,Matrix.kronecker_smul,
    Matrix.one_kronecker_one] at ht

theorem left_stationary [DecidableEq N] [DecidableEq M] {W R : Matrix (N × M) (N × M) ℂ}
    (hw : PositiveProducts W) (hw' : W.IsHermitian) (hr : IsSeparable R)
    (ht : (W*R).trace.re = 0) (L : Matrix N N ℂ) :
    (W*((L ⊗ₖ (1 : Matrix M M ℂ))*R)).trace = 0 := by
  have E := left_bound hw hw' hr L
  have F := left_bound hw hw' hr (Complex.I • L)
  rw [ht,zero_mul] at E
  rw [ht,zero_mul,Matrix.smul_kronecker,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,
    smul_eq_mul,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,neg_sq] at F
  exact Complex.ext (by rw [Complex.zero_re]; nlinarith only [E])
    (by rw [Complex.zero_im]; nlinarith only [F])

theorem right_stationary [DecidableEq N] [DecidableEq M] {W R : Matrix (N × M) (N × M) ℂ}
    (hw : PositiveProducts W) (hw' : W.IsHermitian) (hr : IsSeparable R)
    (ht : (W*R).trace.re = 0) (L : Matrix M M ℂ) :
    (W*(((1 : Matrix N N ℂ) ⊗ₖ L)*R)).trace = 0 := by
  have E := right_bound hw hw' hr L
  have F := right_bound hw hw' hr (Complex.I • L)
  rw [ht,zero_mul] at E
  rw [ht,zero_mul,Matrix.kronecker_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,
    smul_eq_mul,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,neg_sq] at F
  exact Complex.ext (by rw [Complex.zero_re]; nlinarith only [E])
    (by rw [Complex.zero_im]; nlinarith only [F])

end OpenQuantumProblem15.Contact
