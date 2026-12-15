module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.SchmidtBilinear

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Schmidt
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra
variable {n m : ℕ} {R H : State n m} {v : Vec n m}

variable {e : Fin n ↪ Fin m} {s : Fin n → ℝ} {x y : Vec n m} {d : ℝ} {i j k l : Fin n}

theorem coeff_symm (hh : H.IsHermitian) (e : Fin n ↪ Fin m) (i j) :
    coeff H e i j = coeff H e j i := by
  have he := hh.apply (j,e j) (i,e i)
  simpa [coeff,eq_comm] using congrArg Complex.re he

theorem coeff_kernel (hk : H *ᵥ diagV e s = 0) (i) :
    ∑ j, s j * coeff H e i j = 0 := by
  have he := congrArg Complex.re (congrFun hk (i,e i))
  simpa [mulVec,dotProduct,Fintype.sum_prod_type,diagV,mul_ite,
    Complex.re_sum,Complex.mul_re,coeff,mul_comm] using he

theorem coeff_orth (hk : H *ᵥ diagV e s = 0) (u : Row n) :
    Q (coeff H e) u s = 0 := by
  unfold Q
  apply Finset.sum_eq_zero
  intro i _
  simp only [mul_assoc,← Finset.mul_sum,coeff_kernel hk,mul_zero]

theorem coeff_positive (h : Boundary R (diagV e s))
    (hh : H.IsHermitian) (hk : H *ᵥ diagV e s = 0)
    (hp : Valid H e s) (ho : ∀ i j, off H e i j = 0) (u : Row n) :
    0 ≤ Q (coeff H e) u u := by
  obtain ⟨i,hi⟩ := supported h
  have ht : 0 < ∑ j, s j*s j :=
    Finset.sum_pos' (fun j _ => mul_self_nonneg (s j))
      ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩
  let c := -(∑ j, s j*u j)/(∑ j, s j*s j)
  let w := u+c • s
  have hz : ∑ j, s j * ((1 : Row n) j * w j) = 0 := by
    simp only [w,Pi.one_apply,one_mul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      mul_add,mul_left_comm (s _) c,Finset.sum_add_distrib,← Finset.mul_sum]
    rw [show c*(∑ j, s j*s j) = -(∑ j, s j*u j) from div_mul_cancel₀ _ ht.ne',add_neg_cancel]
  have hv := hp.test hz
  have he : Q (off H e) ((1 : Row n)^2) (w^2) = 0 := by simp [Q,ho]
  rw [he,add_zero,one_mul] at hv
  unfold w at hv
  rw [Q_left,Q_symm (coeff_symm hh e) s,coeff_orth hk,mul_zero,add_zero,
    Q_symm (coeff_symm hh e) u,Q_left,Q_symm (coeff_symm hh e) s,
    coeff_orth hk,mul_zero,add_zero] at hv
  exact hv

end Schmidt

end OpenQuantumProblem15
