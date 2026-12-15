module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FaceRegular

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Compress
open PurityContact

variable {n m : ℕ}

noncomputable def contract (v : Vec n m) (x : Fin n → ℂ) (i : Fin m) :=
  ∑ j, star (x j) * v (j,i)

theorem contract_dot (v : Vec n m) (x y) :
    star (contract v x) ⬝ᵥ y = phi v x y := by
  simp only [phi,dotProduct,contract,Pi.star_apply,Pair.prod,star_sum,star_mul,star_star,
    Finset.sum_mul,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem contract_eval (v : Vec n m) (x) :
    eval (vecMulVec v (star v)) x = vecMulVec (contract v x) (star (contract v x)) := by
  ext i j : 2
  simp only [eval,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,piece,contract,vecMulVec_apply,
    Pi.star_apply,star_sum,star_mul,star_star,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem herm_eval {H : State n m} (hh : H.IsHermitian) (x) : (eval H x).IsHermitian := by
  ext i j : 2
  simp only [conjTranspose_apply,eval,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,piece,
    star_sum,star_mul,star_star]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [hh.apply]; ring

theorem col_vec (w u : Fin m → ℂ) :
    vecMulVec w (star w) *ᵥ u = (star w ⬝ᵥ u) • w := by
  ext i
  simp only [mulVec,dotProduct,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem fiber_trace {A : Matrix (Fin m) (Fin m) ℂ} (ha : A.IsHermitian) (w : Fin m → ℂ)
    (hp : ∀ y, star w ⬝ᵥ y = 0 → 0 ≤ (star y ⬝ᵥ A *ᵥ y).re) :
    0 ≤ (defect A (vecMulVec w (star w))).re ∧
    ((defect A (vecMulVec w (star w))).re ≤ 0 → w ≠ 0 →
      ∀ y, star w ⬝ᵥ y = 0 → star y ⬝ᵥ A *ᵥ y = 0) := by
  by_cases hw : w = 0
  · simp [hw,defect]
  let s := ∑ i, ‖w i‖ ^ 2
  have hs : 0 < s := Bridge.sum_norm_sq_pos hw
  let P := vecMulVec w (star w)
  have he : P.trace = (s:ℂ) := Bridge.trace_vecMulVec_self_star w
  have hu : star w ⬝ᵥ w = (s:ℂ) := by rw [← he,trace_vecMulVec,dotProduct_comm]
  let Q : Matrix (Fin m) (Fin m) ℂ := (s:ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) - P
  have hq : Q.IsHermitian :=
    (Matrix.isHermitian_one.smul (show IsSelfAdjoint (s:ℂ) by simp [IsSelfAdjoint])).sub
      (posSemidef_vecMulVec_self_star w).isHermitian
  have heq (y : Fin m → ℂ) : Q *ᵥ y = (s:ℂ) • y - (star w ⬝ᵥ y) • w := by
    rw [show Q = (s:ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) - vecMulVec w (star w) from rfl,
      sub_mulVec,smul_mulVec,one_mulVec,col_vec]
  have orth (y) : star w ⬝ᵥ Q *ᵥ y = 0 := by
    rw [heq,dotProduct_sub,dotProduct_smul,dotProduct_smul,hu,smul_eq_mul,smul_eq_mul,
      mul_comm,sub_self]
  have hqq : Q * Q = (s:ℂ) • Q := by
    have hz : P * Q = 0 := by
      ext i j : 2
      have hk := orth (axis j)
      simp [axis,mulVec,dotProduct,Pi.single_apply,mul_ite] at hk
      simp only [P,Matrix.mul_apply,vecMulVec_apply,mul_assoc,← Finset.mul_sum,Matrix.zero_apply]
      simp only [Pi.star_apply,Complex.star_def,hk,mul_zero]
    conv_lhs => lhs; unfold Q
    rw [Matrix.sub_mul,Matrix.smul_mul,one_mul,hz,sub_zero]
  have hA : (Qᴴ * A * Q).IsHermitian := by
    rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,ha.eq,
      Matrix.mul_assoc]
  have e (y) : star y ⬝ᵥ ((Qᴴ * A * Q) *ᵥ y) = star (Q *ᵥ y) ⬝ᵥ A *ᵥ (Q *ᵥ y) := by
    rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← star_mulVec]
  have hpos : (Qᴴ * A * Q).PosSemidef := by
    apply posSemidef_iff_dotProduct_mulVec.mpr
    refine ⟨hA,fun y => Complex.nonneg_iff.mpr ⟨by rw [e]; exact hp _ (orth y),?_⟩⟩
    exact (hA.im_star_dotProduct_mulVec_self y).symm
  have e0 : (Qᴴ * A * Q).trace.re = s * (defect A P).re := by
    rw [hq.eq,trace_mul_cycle,hqq,Matrix.smul_mul,trace_smul,
      smul_eq_mul,Complex.re_ofReal_mul,trace_mul_comm Q A,defect,he]
    unfold Q
    rw [Matrix.mul_sub,Matrix.mul_smul,mul_one,trace_sub,trace_smul,smul_eq_mul,mul_comm (s:ℂ)]
  have hn := Complex.nonneg_iff.mp hpos.trace_nonneg
  have hl := hn.1
  rw [e0] at hl
  refine ⟨nonneg_of_mul_nonneg_right hl hs,fun hz _ y hy => ?_⟩
  have hzero := hpos.trace_eq_zero_iff.mp (Complex.ext
    (le_antisymm (e0.trans_le (mul_nonpos_of_nonneg_of_nonpos hs.le hz)) hn.1) hn.2.symm)
  have h1 := e y
  rw [hzero,zero_mulVec,dotProduct_zero,heq,hy,zero_smul,sub_zero,star_smul,
    Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at h1
  have hne := Complex.ofReal_ne_zero.mpr hs.ne'
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_left (star_ne_zero.mpr hne))).resolve_left hne

end Compress
end OpenQuantumProblem15
