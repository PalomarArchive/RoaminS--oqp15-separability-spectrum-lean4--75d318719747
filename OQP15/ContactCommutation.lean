module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.GapDensity

@[expose] public section

/- OQP15.OrbitVariation -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitVariation
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress
variable {n m : ℕ}

noncomputable def twist (c t : ℝ) : ℂ :=
  ⟨-2*c/(c^2+t^2),2*t/(c^2+t^2)⟩

theorem twist_sq {c : ℝ} (hc : 0 < c) (t : ℝ) :
    twist c t * star (twist c t) = ((4/(c^2+t^2) : ℝ) : ℂ) := by
  have hp : 0 < c^2+t^2 := by positivity
  apply Complex.ext <;>
    simp only [twist,Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.conj_re,
      Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im] <;> field_simp <;> ring

theorem twist_unitary {Q : State n m} {c : ℝ} (hc : 0 < c) (hQ : Q.IsHermitian)
    (hq : Q * Q = (c:ℂ) • Q) (t : ℝ) :
    1 + twist c t • Q ∈ unitaryGroup _ ℂ := by
  have h : twist c t + star (twist c t) + twist c t * star (twist c t) * (c:ℂ) = 0 := by
    rw [twist_sq hc]
    apply Complex.ext <;>
      simp only [twist,Complex.star_def,Complex.add_re,Complex.add_im,Complex.mul_re,
        Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,
        Complex.ofReal_im,Complex.zero_re,Complex.zero_im] <;> ring
  have hs : star Q = Q := hQ.eq
  apply mem_unitaryGroup_iff.mpr
  simp only [star_add,star_one,star_smul,hs,Matrix.add_mul,Matrix.mul_add,
    Matrix.one_mul,Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,hq,smul_smul]
  have hh := congrArg (fun z : ℂ => z • Q) h
  simp only [zero_smul] at hh
  linear_combination (norm := module) hh

theorem slope {u v : ℝ} (h : ∀ t : ℝ, 0 ≤ u+t*v) : v = 0 := by
  by_contra hv
  have hh := h ((-1-u)/v)
  rw [div_mul_cancel₀ _ hv] at hh
  linarith

theorem real_pair {A B : ℂ} {c : ℝ} (hc : 0 < c)
    (h : ∀ t : ℝ, 0 ≤ (twist c t*A+star (twist c t)*star A+
      (twist c t*star (twist c t))*B).re) : star A = A := by
  have hi : -4*A.im = 0 := by
    apply slope (u := -4*c*A.re+4*B.re)
    intro t
    have hh := h t
    rw [twist_sq hc] at hh
    simp only [twist,Complex.star_def,Complex.add_re,Complex.mul_re,
      Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im] at hh
    have hp : 0 < c^2+t^2 := by positivity
    field_simp at hh
    linarith
  apply Complex.ext
  · rfl
  · rw [Complex.star_def,Complex.conj_im]
    linarith

theorem stationary_trace {W R Q : State n m} (hw : W.IsHermitian)
    (hr : R.IsHermitian) (hz : (W*R).trace = 0)
    (hm : ∀ U ∈ unitaryGroup _ ℂ, 0 ≤ (U*W*star U*R).trace.re)
    {c : ℝ} (hc : 0 < c) (hQ : Q.IsHermitian) (hq : Q*Q = (c:ℂ) • Q) :
    (Q*W*R).trace = (W*Q*R).trace := by
  have ha : star (Q*W*R).trace = (W*Q*R).trace := by
    rw [← trace_conjTranspose,conjTranspose_mul,conjTranspose_mul,hQ.eq,hw.eq,hr.eq,
      trace_mul_comm R]
  rw [← ha]
  symm
  apply real_pair (B := (Q*W*Q*R).trace) hc
  intro t
  rw [ha]
  have hs : star Q = Q := hQ.eq
  have hh := hm _ (twist_unitary hc hQ hq t)
  simp only [star_add,star_one,star_smul,hs,Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,
    Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,trace_add,trace_smul,smul_eq_mul,hz] at hh
  convert hh using 2
  ring

end OrbitVariation

end OpenQuantumProblem15

end

/- OQP15.ContactCommutation -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitVariation
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress
variable {n m : ℕ}

theorem polar_zero {H : State n m} (h : ∀ x, pairing H x x = 0) : H = 0 := by
  have hh (x y) : pairing H x y = 0 := by
    refine linear_isolate _ _ (pairing H y x) _ (h x) (h y) (fun t => ?_)
    rw [← pair_right,← pair_right,← pair_left,h]
  ext i j : 2
  simpa [pairing,mulVec,dotProduct,Pi.single_apply,ite_mul,mul_ite,
    apply_ite (star : ℂ → ℂ)] using hh (Pi.single i (1:ℂ)) (Pi.single j (1:ℂ))

theorem stationary {W R : State n m} (hw : W.IsHermitian) (hr : R.IsHermitian)
    (hz : (W*R).trace = 0)
    (hm : ∀ U ∈ unitaryGroup _ ℂ, 0 ≤ (U*W*star U*R).trace.re) :
    W*R = R*W := by
  apply sub_eq_zero.mp
  apply polar_zero
  intro x
  by_cases hx : x = 0
  · simp [hx,pairing]
  have hc := Bridge.sum_norm_sq_pos hx
  have hq : dy x x * dy x x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) • dy x x := by
    rw [dy_mul,mass]
  have hh := stationary_trace hw hr hz hm hc (dy_adj x x) hq
  rw [Matrix.mul_assoc,trace_mul_comm (dy x x),trace_mul_cycle W (dy x x) R,dy,
    mul_vecMulVec,mul_vecMulVec,trace_vecMulVec,trace_vecMulVec] at hh
  rw [pairing,sub_mulVec,dotProduct_sub,dotProduct_comm,dotProduct_comm (star x),hh,sub_self]

theorem kernel_trace (R : State n m) (v : Vec n m) :
    (partialTranspose (proj v)*R).trace = form (partialTranspose R) v := by
  have ht := pt_trace_pair (proj v) (partialTranspose R)
  rw [pt_invol] at ht
  rw [ht,trace_mul_comm,proj,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  rfl

theorem kernel_commutes {R : State n m} (hr : IsDensityMatrix R)
    (ha : IsAbsolutelyPPT R) {v : Vec n m} (hv : partialTranspose R *ᵥ v = 0) :
    partialTranspose (proj v)*R = R*partialTranspose (proj v) := by
  refine stationary (pt_hermitian (proj_hermitian v)) hr.1.isHermitian ?_ ?_
  · rw [kernel_trace,form,hv,dotProduct_zero]
  · intro U hu
    simpa using appt_test ha hu v 1

theorem invariant_kernel {R U : State n m} (ha : IsAbsolutelyPPT R)
    {v : Vec n m} (hv : partialTranspose R *ᵥ v = 0)
    (hu : U ∈ unitaryGroup _ ℂ)
    (he : U * partialTranspose (proj v) = partialTranspose (proj v) * U) :
    partialTranspose (U*R*star U) *ᵥ v = 0 := by
  apply (ha U hu).dotProduct_mulVec_zero_iff.mp
  change form _ _ = 0
  rw [← kernel_trace,← Matrix.mul_assoc,← Matrix.mul_assoc,← he,Matrix.mul_assoc U,
    trace_mul_cycle,mem_unitaryGroup_iff'.mp hu,one_mul,kernel_trace,form,hv,dotProduct_zero]

end OrbitVariation

end OpenQuantumProblem15

end
