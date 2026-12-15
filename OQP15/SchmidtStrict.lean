module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.SchmidtEquality
public import OQP15.SchmidtRayleigh

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Schmidt
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra
variable {n m : ℕ} {R H : State n m} {v : Vec n m}

variable {e : Fin n ↪ Fin m} {s : Fin n → ℝ} {x y : Vec n m} {d : ℝ} {i j k l : Fin n}

variable {a b : ℝ}

theorem bounded_saturated (h : Boundary R (diagV e s))
    (q : Interval R e a b) (hl : ∀ i j, lower R e i j = b)
    (hu : ∀ i j, i ≠ j → upper R e i j = a) : BoundedEigen R a b := by
  intro d x hx hd
  by_cases hb : d=b
  · rw [hb]; exact ⟨le_rfl,q.order⟩
  by_cases ha : d=a
  · rw [ha]
    exact ⟨q.order,le_rfl⟩
  have hh := h.2.1.1.isHermitian
  have hc := h.2.2.2.2.2.2.2
  have hy : ∀ i j, x (i,e j) = 0 := by
    intro i j
    by_cases hn : i=j
    · subst j
      have he := (flat_plus h i i).eigen hh hc (diag_eigen e s i) (center_unit _ _)
      have ht := hl i i
      rw [lower,ite_eq_left rfl] at ht
      rw [ht] at he
      rw [← coordinate i (e i) x]
      exact distinct_dot hh he hd (Ne.symm hb)
    have hp := signed_sum h hn
    have hq := signed_diff h hn
    rw [hl] at hp
    rw [hu i j hn] at hq
    have h1 := distinct_dot hh (show Eigen R b _ from hp) hd (Ne.symm hb)
    have h2 := distinct_dot hh (show Eigen R a _ from hq) hd (Ne.symm ha)
    rw [star_add,add_dotProduct,coordinate,coordinate] at h1
    rw [star_sub,sub_dotProduct,coordinate,coordinate] at h2
    linear_combination h1 / 2 + h2 / 2
  rw [← form_eigen hd hx]
  exact q.out _ hy hx

theorem strict (hn : 2 ≤ n) (hm : 2 ≤ m) (h : Boundary R (diagV e s))
    (q : Interval R e a b) : ((n:ℝ)-1)*a < ((n:ℝ)+1)*b := by
  by_contra! hle
  obtain ⟨hl,hu,he⟩ := saturated hn h q hle
  have hb {x : Vec n m} (hx : star x ⬝ᵥ x = 1) := eigen_bounds h.2.1.1.isHermitian (bounded_saturated h q hl hu) hx
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  apply h.exceeds hn hm
  intro x y hx hy
  refine (hb hx).2.trans ?_
  change a ≤ ((n:ℝ)+1)/(n-1)*(form R y).re
  rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < (n:ℝ)-1),mul_comm a,he]
  exact mul_le_mul_of_nonneg_left (hb hy).1 (by linarith)

end Schmidt

end OpenQuantumProblem15
