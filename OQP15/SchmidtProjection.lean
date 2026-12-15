module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.SchmidtEntry
public import OQP15.KondraLifting

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Schmidt
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra
variable {n m : ℕ} {R H : State n m} {v : Vec n m}

variable {e : Fin n ↪ Fin m} {s : Fin n → ℝ} {x y : Vec n m} {d : ℝ} {i j k l : Fin n}

noncomputable def patch (e : Fin n ↪ Fin m) (b : Fin m) : ℂ := by
  classical
  exact if b ∈ Set.range e then 0 else 1

noncomputable def P (e : Fin n ↪ Fin m) : State n m := diagonal fun p => patch e p.2

theorem patch_in (e : Fin n ↪ Fin m) (j) : patch e (e j) = 0 := by
  simp [patch]

theorem patch_out {b} (hb : b ∉ Set.range e) : patch e b = 1 := by
  simp [patch,hb]

theorem P_herm (e : Fin n ↪ Fin m) : (P e).IsHermitian := by
  rw [P,IsHermitian,diagonal_conjTranspose]
  congr 1
  funext p
  simp [patch,apply_ite (star : ℂ → ℂ)]

theorem P_idem (e : Fin n ↪ Fin m) : P e*P e = P e := by
  rw [P,diagonal_mul_diagonal]
  congr 1
  funext p
  unfold patch
  split <;> simp

theorem P_action (e : Fin n ↪ Fin m) (x : Vec n m) (p) :
    (P e *ᵥ x) p = patch e p.2 * x p := by
  simp [P,mulVec,dotProduct,diagonal_apply,ite_mul]

theorem patch_bp (hh : H.IsHermitian) (hp : ∀ a b, phi (diagV e s) a b = 0 →
    0 ≤ (form H (Pair.prod a b)).re) :
    IsProductPositive (P e * partialTranspose H * P e) := by
  refine ⟨sandwich_herm (P_herm e) (pt_hermitian hh),fun a b => ?_⟩
  let c := fun j => patch e j * b j
  have he : P e *ᵥ Pair.prod a b = Pair.prod a c := by
    funext p
    rw [P_action]
    simp only [Pair.prod,c]
    ring
  change 0 ≤ (pairing _ (Pair.prod a b) (Pair.prod a b)).re
  rw [sandwich (P_herm e),he,pairing,pt_product]
  apply hp
  simp [phi,dotProduct,diagV,Pair.prod,c,Fintype.sum_prod_type,ite_mul,
    apply_ite (star : ℂ → ℂ),patch_in]

end Schmidt

end OpenQuantumProblem15
