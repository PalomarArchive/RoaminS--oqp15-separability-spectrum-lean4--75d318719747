module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.SchmidtProjection
public import OQP15.SchmidtDual

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Schmidt
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra
variable {n m : ℕ} {R H : State n m} {v : Vec n m}

variable {e : Fin n ↪ Fin m} {s : Fin n → ℝ} {x y : Vec n m} {d : ℝ} {i j k l : Fin n}

noncomputable def fill (R : State n m) (e : Fin n ↪ Fin m) (b : ℝ) :=
  P e * R * P e + (b:ℂ) • (1 - P e)

theorem fill_herm (hr : R.IsHermitian) (e : Fin n ↪ Fin m) (b : ℝ) :
    (fill R e b).IsHermitian := by
  apply (sandwich_herm (P_herm e) hr).add
  rw [IsHermitian,conjTranspose_smul,conjTranspose_sub,conjTranspose_one,(P_herm e).eq]
  simp

theorem on_outside {b : ℝ} (hd : Eigen (fill R e b) d x) (hb : b ≠ d) :
    P e *ᵥ x = x := by
  have hh : (1 - P e) * fill R e b = (b:ℂ) • (1-P e) := by
    have hz : (1-P e)*P e = 0 := by rw [sub_mul,one_mul,P_idem,sub_self]
    rw [fill,mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,hz,zero_mul,zero_mul,zero_add,
      Matrix.mul_smul,mul_sub,mul_one,hz,sub_zero]
  have he : (b:ℂ) • ((1-P e) *ᵥ x) = (d:ℂ) • ((1-P e) *ᵥ x) := by
    rw [← smul_mulVec,← hh,← mulVec_mulVec,hd,Matrix.mulVec_smul]
  have hz : (1-P e) *ᵥ x = 0 := by
    have ht := sub_eq_zero.mpr he
    rw [← sub_smul] at ht
    exact (smul_eq_zero.mp ht).resolve_left (sub_ne_zero.mpr (Complex.ofReal_injective.ne hb))
  rw [sub_mulVec,one_mulVec] at hz
  exact (sub_eq_zero.mp hz).symm

theorem fill_bounds {a b : ℝ} (ho : b ≤ a)
    (ht : ∀ x : Vec n m, (∀ i j, x (i,e j) = 0) → star x ⬝ᵥ x = 1 →
      b ≤ (form R x).re ∧ (form R x).re ≤ a) : BoundedEigen (fill R e b) a b := by
  intro d x hx hd
  by_cases hb : b=d
  · rw [← hb]
    exact ⟨le_rfl,ho⟩
  have he := on_outside hd hb
  have hz (i j) : x (i,e j) = 0 := by rw [← he,P_action,patch_in,zero_mul]
  have hh : form (fill R e b) x = form R x := by
    rw [form,fill,add_mulVec,smul_mulVec,sub_mulVec,one_mulVec,he,sub_self,smul_zero,
      add_zero,← mulVec_mulVec,he,← mulVec_mulVec,Kondra.move_dot (P_herm e),he]
    rfl
  rw [← form_eigen hd hx,hh]
  exact ht _ hz hx

theorem fill_trace (H R : State n m) (e : Fin n ↪ Fin m) (b : ℝ) :
    (P e*H*P e*fill R e b).trace = (P e*H*P e*R).trace := by
  have he : P e*H*P e*P e = P e*H*P e := by rw [Matrix.mul_assoc (P e*H),P_idem]
  rw [fill,mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,he,Matrix.mul_smul,
    mul_sub,mul_one,he,sub_self,smul_zero,add_zero,trace_mul_cycle,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,P_idem]

end Schmidt

end OpenQuantumProblem15
