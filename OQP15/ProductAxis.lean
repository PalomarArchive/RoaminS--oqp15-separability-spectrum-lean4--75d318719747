module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.ProductMaximum

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Maximal
open PurityContact Compress
variable {n m : ℕ}

open GurvitsBarnum.Contr in
theorem normalize_factor {a : Fin n → ℂ} (ha : a ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ star (c • a) ⬝ᵥ (c • a) = 1 := by
  have hn : vn a ≠ 0 := by unfold vn; simpa using ha
  refine ⟨(vn a:ℂ)⁻¹,inv_ne_zero (Complex.ofReal_ne_zero.mpr hn),?_⟩
  rw [star_dot_self_eq,vn_smul]
  simp [Real.norm_of_nonneg (vn_nonneg a),hn]

theorem rank_test {a : Fin n → ℂ} {b : Fin m → ℂ}
    (hu : star (Pair.prod a b) ⬝ᵥ Pair.prod a b = 1) :
    ∃ x y, star x ⬝ᵥ x = 1 ∧ star y ⬝ᵥ y = 1 ∧
      L (vecMulVec (Pair.prod a b) (star (Pair.prod a b))) x y x y = 1 := by
  have ha : a ≠ 0 := by
    intro he
    simp [he,Pair.prod,dotProduct] at hu
  have hb : b ≠ 0 := by
    intro he
    simp [he,Pair.prod,dotProduct] at hu
  obtain ⟨s,_,hs⟩ := normalize_factor ha
  obtain ⟨t,_,ht⟩ := normalize_factor hb
  refine ⟨s • a,t • b,hs,ht,?_⟩
  have hh (x : Fin n → ℂ) (y : Fin m → ℂ) : star (Pair.prod x y) ⬝ᵥ Pair.prod x y =
      (star x ⬝ᵥ x) * (star y ⬝ᵥ y) := by
    simp only [Pair.prod,dotProduct,Fintype.sum_prod_type,Pi.star_apply,star_mul,
      Finset.sum_mul,Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have he : Pair.prod (s • a) (t • b) = (s*t) • Pair.prod a b := by
    ext k
    simp only [Pair.prod,Pi.smul_apply,smul_eq_mul]
    ring
  have hproj : vecMulVec (Pair.prod a b) (star (Pair.prod a b)) *ᵥ Pair.prod (s • a) (t • b) =
      Pair.prod (s • a) (t • b) := by
    rw [he,Matrix.mulVec_smul,dyad_vec,hu,one_smul]
  rw [L,hproj,hh,hs,ht,mul_one]

noncomputable def axisProjector (i : Fin n) (j : Fin m) : State n m :=
  vecMulVec (Pi.single (i,j) (1:ℂ)) (star (Pi.single (i,j) (1:ℂ)))

theorem only_axis {v : Vec n m} {i : Fin n} {j : Fin m} (hu : star v ⬝ᵥ v = 1)
    (hi : 1 ≤ (vecMulVec v (star v) (i,j) (i,j)).re) :
    vecMulVec v (star v) = axisProjector i j := by
  rw [mass] at hu
  have ht : ∑ k, ‖v k‖ ^ 2 = 1 := by exact_mod_cast hu
  rw [vecMulVec_apply,Pi.star_apply,Complex.star_def,Complex.mul_conj',← Complex.ofReal_pow,
    Complex.ofReal_re] at hi
  have he : ‖v (i,j)‖ ^ 2 = 1 := le_antisymm
    ((Finset.single_le_sum (f:=fun k => ‖v k‖^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ _)).trans_eq ht) hi
  have hz (k) (hk : k ≠ (i,j)) : v k = 0 := by
    have hh := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun k => ‖v k‖^2)
      (Finset.subset_univ ({k,(i,j)} : Finset _)) (fun _ _ _ => sq_nonneg _)
    simp [hk,ht,he] at hh
    exact hh
  ext k l : 2
  by_cases hk : k = (i,j)
  · subst k
    by_cases hl : l = (i,j)
    · subst l
      simp only [axisProjector,vecMulVec_apply,Pi.single_eq_same,Pi.star_apply,
        star_one,mul_one,Complex.star_def,Complex.mul_conj',← Complex.ofReal_pow,he,
        Complex.ofReal_one]
    · simp [axisProjector,vecMulVec_apply,hz l hl,hl]
  · simp [axisProjector,vecMulVec_apply,hz k hk,Pi.single_apply,hk]

end Maximal
end OpenQuantumProblem15
