module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.ProductTest

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Maximal
open PurityContact Compress

variable {n m : ℕ}

theorem appt_test {R U : State n m} (hr : IsAbsolutelyPPT R) (hu : U ∈ unitaryGroup _ ℂ)
    (v : Vec n m) (d : ℝ) :
    0 ≤ (((d:ℂ)^2 • (U * partialTranspose (proj v) * star U)) * R).trace.re := by
  have hv := hr (star U) (by
    rw [mem_unitaryGroup_iff,star_star]
    exact mem_unitaryGroup_iff'.mp hu)
  rw [star_star] at hv
  have he : (U * partialTranspose (proj v) * star U * R).trace =
      (proj v * partialTranspose (star U * R * U)).trace := by
    have hh := pt_trace_pair (proj v) (partialTranspose (star U * R * U))
    rw [pt_invol] at hh
    rw [← hh]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm U]
    simp only [Matrix.mul_assoc]
  have hg := (Complex.nonneg_iff.mp (hv.dotProduct_mulVec_nonneg v)).1
  rw [Matrix.smul_mul,trace_smul,he,trace_mul_comm,proj,mul_vecMulVec,
    trace_vecMulVec,dotProduct_comm,smul_eq_mul,← Complex.ofReal_pow,Complex.re_ofReal_mul]
  exact mul_nonneg (sq_nonneg d) hg

noncomputable def errorTerm (U : State n m) (d : ℝ) (t : Vec n m) :=
  partialTranspose (proj t) - ((d:ℂ)^2)⁻¹ • (U * partialTranspose (proj t) * star U)

theorem detected_test {R W : State n m} (hr : IsAbsolutelyPPT R)
    (hne : (W*R).trace.re < 0) {i : Fin n} {j : Fin m} {X t : Vec n m}
    (hx : Far i j X) (ht : Far i j t) (hu : star X ⬝ᵥ X = 1) {z d : ℝ} (hd : 0 < d)
    (hd' : d^2 = 1 + z^2) :
    let e := center i j
    let U := spin e X z d
    ((remnant i j W ((z:ℂ) • X) t + errorTerm U d t) * R).trace.re < 0 := by
  let e := center i j
  let U := spin e X z d
  let v := e + (((d^2)⁻¹:ℝ):ℂ) • t
  have hh := appt_test hr (spin_unitary (far_frame hx hu) hd hd') v d
  have hc : partialTranspose (proj (e + t)) =
      proj e + crossing i j t + partialTranspose (proj t) := by
    simpa only [Complex.ofReal_one,one_smul,one_pow] using pt_expand i j t 1
  have he : remnant i j W ((z:ℂ) • X) t + errorTerm U d t =
      W - (d:ℂ)^2 • (U * partialTranspose (proj v) * star U) := by
    unfold remnant errorTerm v U e
    rw [test_identity hx ht hu z d hd,hc]
    abel
  change ((remnant i j W ((z:ℂ) • X) t + errorTerm U d t) * R).trace.re < 0
  rw [he,Matrix.sub_mul,trace_sub,Complex.sub_re]
  exact sub_neg.mpr (hne.trans_le hh)

end Maximal
end OpenQuantumProblem15
