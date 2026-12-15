module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.KondraChoi

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Kondra
open GurvitsBarnum GurvitsBarnum.Contr PurityContact
variable {n m : ℕ}

noncomputable def inject (i : Fin n) (u : Fin m → ℂ) : Vec n m :=
  fun p => if p.1=i then u p.2 else 0

theorem inject_vn (i : Fin n) (u : Fin m → ℂ) : vn (inject i u) = vn u := by
  have he : vn (inject i u)^2 = vn u^2 := by
    rw [vn_sq,vn_sq]
    simp [inject,dotProduct,Fintype.sum_prod_type,apply_ite (star : ℂ → ℂ),ite_mul,
      Finset.sum_ite_irrel]
  exact (sq_eq_sq₀ (vn_nonneg _) (vn_nonneg _)).mp he

theorem inject_pair (A : State n m) (i j : Fin n) (u v : Fin m → ℂ) :
    star (inject i u) ⬝ᵥ A *ᵥ inject j v = star u ⬝ᵥ matBlock A i j *ᵥ v := by
  simp [inject,dotProduct,mulVec,Fintype.sum_prod_type,apply_ite (star : ℂ → ℂ),ite_mul,
    mul_ite,Finset.sum_ite_irrel]

theorem bdd_block {A : State n m} (ha : Bdd 1 A) (i j : Fin n) :
    Bdd 1 (matBlock A i j) := by
  intro u v
  simpa only [inject_pair,inject_vn] using ha (inject i u) (inject j v)

theorem trace_blocks (W A : State n m) :
    (W*A).trace.re = ∑ i, ∑ j, (choiMap W (matBlock A i j) i j).re := by
  rw [← star_omega_idTensor_choiMap]
  simp only [dotProduct,mulVec,GurvitsBarnum.omega,Fintype.sum_prod_type,idTensor_apply,
    Pi.star_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    apply_ite (star : ℂ → ℂ),star_one,star_zero,ite_mul,one_mul,zero_mul,Complex.re_sum]

noncomputable def deficit (W A : State n m) (i j : Fin n) : ℝ :=
  (choiMap W 1 i i).re + (choiMap W 1 j j).re - 2*(choiMap W (matBlock A i j) i j).re

theorem deficit_sum (W A : State n m) :
    ∑ i, ∑ j, deficit W A i j = 2*((n:ℝ)*W.trace.re-(W*A).trace.re) := by
  have ht : ∑ i, (choiMap W 1 i i).re = W.trace.re := by
    simp only [choiMap_one_apply,trace,diag,Fintype.sum_prod_type,Complex.re_sum]
  simp only [deficit,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,ht,← trace_blocks]
  ring

theorem dual_bound (hm : 0 < m) {W A : State n m} (hw : IsProductPositive W)
    (ha : Bdd 1 A) : (W*A).trace.re ≤ (n:ℝ)*W.trace.re ∧
    ((W*A).trace.re = (n:ℝ)*W.trace.re → ∀ i j, deficit W A i j = 0) := by
  have h (i j) : 0 ≤ deficit W A i j :=
    sub_nonneg.mpr (choi_bound hm hw (bdd_block ha i j) i j)
  have he := deficit_sum W A
  constructor
  · have hh := Finset.sum_nonneg (s := Finset.univ) fun i _ =>
      Finset.sum_nonneg (s := Finset.univ) fun j _ => h i j
    linarith
  intro hz i j
  have hi := Finset.single_le_sum (s := Finset.univ)
    (f := fun a => ∑ b, deficit W A a b)
    (fun _ _ => Finset.sum_nonneg fun _ _ => h _ _) (Finset.mem_univ i)
  have hj := Finset.single_le_sum (s := Finset.univ)
    (f := fun b => deficit W A i b) (fun _ _ => h i _) (Finset.mem_univ j)
  exact le_antisymm (by linarith only [hj.trans hi,he,hz]) (h i j)

end Kondra

end OpenQuantumProblem15
