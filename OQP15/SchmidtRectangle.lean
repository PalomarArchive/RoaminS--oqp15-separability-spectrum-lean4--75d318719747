module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.SchmidtStrict
public import OQP15.SchmidtCut
public import OQP15.SchmidtExtension

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Schmidt
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra
variable {n m : ℕ} {R H : State n m} {v : Vec n m}

variable {e : Fin n ↪ Fin m} {s : Fin n → ℝ} {x y : Vec n m} {d : ℝ} {i j k l : Fin n}

theorem rectangle (hn : 2 ≤ n) (hm : 2 ≤ m)
    (h : Boundary R (diagV e s)) (hs : ∀ i, 0 ≤ s i)
    (hh : H.IsHermitian) (hp : ∀ a b, phi (diagV e s) a b = 0 →
      0 ≤ (form H (Pair.prod a b)).re) :
    0 ≤ (P e*H).trace.re ∧ ∃ ε : ℝ, 0 < ε ∧
      ε*(P e*H).trace.re ≤ (P e*partialTranspose H*P e*R).trace.re := by
  obtain ⟨a,b,q⟩ := interval hn h hs
  have hw := patch_bp hh hp
  have hx := strict hn hm h q
  obtain ⟨ε,he,ht⟩ := dual_interval hn (by omega : 0 < m)
    (fill_herm h.2.1.1.isHermitian e b) (fill_bounds q.order q.out) hw q.pos hx
  have hu : 0 ≤ (P e*partialTranspose H*P e).trace.re :=
    GurvitsBarnum.Witness.trace_re_nonneg_of_blockPositive
      (fun _ hφ h1 => GurvitsBarnum.contractionBound_of_isPositiveMap hφ h1) hw.1 hw.2
  have hv : (P e*partialTranspose H*P e).trace = (P e*H).trace := by
    rw [trace_mul_cycle,P_idem]
    simp only [Matrix.trace,Matrix.diag,P,diagonal_mul,partialTranspose]
  rw [hv] at hu ht
  rw [fill_trace] at ht
  exact ⟨hu,ε,he,ht⟩

noncomputable def axis (H : State n m) (e : Fin n ↪ Fin m) (i j : Fin n) :=
  (H (i,e j) (i,e j)).re

noncomputable def coeff (H : State n m) (e : Fin n ↪ Fin m) (i j : Fin n) :=
  (H (i,e i) (j,e j)).re

theorem cost (h : Boundary R (diagV e s)) (H : State n m) (i j) :
    ((partialTranspose H*R) (i,e j) (i,e j)).re =
    (lower R e i j + weight R e i j) * axis H e i j - weight R e i j * coeff H e i j := by
  rw [← center_col (partialTranspose H*R) i (e j) (i,e j),← mulVec_mulVec,column h,
    mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_smul,Pi.sub_apply,Pi.smul_apply,
    Pi.smul_apply,center_col,center_col,smul_eq_mul,smul_eq_mul,
    Complex.sub_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  rfl

end Schmidt

end OpenQuantumProblem15
