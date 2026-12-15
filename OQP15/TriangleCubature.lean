module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TrianglePowers

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
theorem mixed01 (p q : ℕ) : twelve (mono p q 0 1) = 0 :=
  mono_mixed _ _ _ _ (by decide) (by decide) (by decide)

theorem mixed02 (p q : ℕ) : twelve (mono p q 0 2) = 0 :=
  mono_mixed _ _ _ _ (by decide) (by decide) (by decide)

theorem mixed10 (p q : ℕ) : twelve (mono p q 1 0) = 0 :=
  mono_mixed _ _ _ _ (by decide) (by decide) (by decide)

theorem mixed12 (p q : ℕ) : twelve (mono p q 1 2) = 0 :=
  mono_mixed _ _ _ _ (by decide) (by decide) (by decide)

theorem mixed20 (p q : ℕ) : twelve (mono p q 2 0) = 0 :=
  mono_mixed _ _ _ _ (by decide) (by decide) (by decide)

theorem mixed21 (p q : ℕ) : twelve (mono p q 2 1) = 0 :=
  mono_mixed _ _ _ _ (by decide) (by decide) (by decide)

noncomputable def spike (i j k l : I) :=
  if i=1 ∧ j=0 ∧ k=0 ∧ l=0 then (slopeR:ℂ) else 0

set_option maxHeartbeats 1800000 in
theorem cubature (i j k l : I) :
    twelve (monomial i j k l) =
      (if i=j ∧ k=l then 1/2 else 0) +
      (if i=l ∧ j=k then 1/2 else 0) +
      (spike i j k l + spike j i k l + spike k i j l + spike l i j k) := by
  rw [powers]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [spike,count2,m00,m01,m02,m10,m11,m12,m20,m21,m22,
      mt00,mt01,mt10,mt11,mtt,mixed01,mixed02,mixed10,mixed12,mixed20,mixed21]

noncomputable def quartic (T : Tensor) (x : I → ℂ) :=
  ∑ i, ∑ j, ∑ k, ∑ l, (star (x i)*x j*(star (x k)*x l))*T i j k l

noncomputable def gaussian (T : Tensor) :=
  (∑ i, ∑ k, T i i k k) + ∑ i, ∑ j, T i j j i

noncomputable def linear (T : Tensor) :=
  T 1 0 0 0 + T 0 1 0 0 + T 0 0 1 0 + T 0 0 0 1

set_option maxHeartbeats 1000000 in
theorem twelve_identity (T : Tensor) :
    twelve (fun z y => quartic T (node z y)) = gaussian T / 2 + (slopeR:ℂ)*linear T := by
  have he (i j k l) :
      twelve (fun z y => (star (node z y i) * node z y j *
        (star (node z y k) * node z y l)) * T i j k l) =
      twelve (monomial i j k l)*T i j k l := twelve_mul _ _
  simp only [quartic,twelve_sum,he,cubature,spike,add_mul,Finset.sum_add_distrib]
  simp [ite_and,ite_mul,Finset.sum_ite_irrel,← Finset.mul_sum,gaussian,linear]
  ring

theorem twelve_bound {T : Tensor} (ht : ∀ x, 0 ≤ (quartic T x).re) :
    0 ≤ (gaussian T).re / 2 + slopeR*(linear T).re := by
  have he := twelve_pos (F:=fun z y => quartic T (node z y)) (fun _ _ => ht _)
  rw [twelve_identity,Complex.add_re,Complex.div_ofNat_re,Complex.re_ofReal_mul] at he
  exact he

end Triangle

end OpenQuantumProblem15
