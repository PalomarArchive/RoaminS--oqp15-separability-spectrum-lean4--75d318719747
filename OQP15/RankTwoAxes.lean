module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.RankTwoContact

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace RankTwo
open PurityContact _root_.OpenQuantumProblem15.Maximal OrbitVariation

noncomputable def exchange : Factor :=
  fun i j => if (![0,2,1] : Fin 3 → Fin 3) i = j then 1 else 0

theorem exchange_unit : exchange ∈ unitaryGroup _ ℂ := by
  apply mem_unitaryGroup_iff.mpr
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Matrix.star_apply,exchange,Fin.sum_univ_succ,Matrix.one_apply]

noncomputable def flip (x : V) := (exchange ⊗ₖ exchange) *ᵥ x

theorem flip_at (x : V) (i j : Fin 3) :
    flip x (i,j) = x ((![0,2,1] : Fin 3 → Fin 3) i,(![0,2,1] : Fin 3 → Fin 3) j) := by
  simp [flip,mulVec,dotProduct,Fintype.sum_prod_type,kroneckerMap_apply,exchange,ite_mul]

variable {x y : V}

theorem second (hd : AlignedDrop) (h : Contact x y) (ha : Aligned x y)
    (hx : Half x) : Half (flip y) ∧ star (flip y) ⬝ᵥ flip y = 1 := by
  have hh := (h.change (u:=y) (v:=x)
    ⟨h.frame.ri,h.frame.le,h.frame.rl,h.frame.lr⟩ (add_comm _ _)).local_move
    exchange_unit exchange_unit
  refine ⟨hd _ _ hh ⟨fun j => ?_,?_,?_⟩,hh.frame.le⟩
  · rw [show (exchange ⊗ₖ exchange) *ᵥ x = flip x by rfl,flip_at,flip_at]
    constructor <;> apply hx.support h.frame.le <;> simp
  · change flip y (2,1) = 0
    rw [flip_at]
    exact (ha.1 1).2
  · change flip y (1,2) = 0
    rw [flip_at]
    exact (ha.1 1).1

noncomputable def phasePair (a b : ℂ) : Factor :=
  diagonal ![1,(Real.sqrt 2 : ℂ)*a,(Real.sqrt 2 : ℂ)*b]

theorem phase_unit {a b : ℂ} (ha : ‖a‖^2=1/2) (hb : ‖b‖^2=1/2) :
    phasePair a b ∈ unitaryGroup _ ℂ := by
  have he (z : ℂ) (h : ‖z‖^2=1/2) :
      ((Real.sqrt 2 : ℂ)*z)*((Real.sqrt 2 : ℂ)*((starRingEnd ℂ) z)) = 1 := by
    rw [mul_mul_mul_comm,← sq,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num),
      Complex.mul_conj',← Complex.ofReal_pow,h]
    norm_num
  apply mem_unitaryGroup_iff.mpr
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Matrix.star_apply,
    phasePair,diagonal_apply,he _ ha,he _ hb]

theorem phase_act (a b c d : ℂ) (v : V) (i j : Fin 3) :
    ((phasePair a b ⊗ₖ phasePair c d) *ᵥ v) (i,j) =
    (![1,(Real.sqrt 2 : ℂ)*a,(Real.sqrt 2 : ℂ)*b] i)*
      (![1,(Real.sqrt 2 : ℂ)*c,(Real.sqrt 2 : ℂ)*d] j)*v (i,j) := by
  simp [phasePair,mulVec,dotProduct,kroneckerMap_apply,Fintype.sum_prod_type,
    diagonal_apply,ite_mul,mul_ite]

theorem aligned_canonical (hd : AlignedDrop) (h : Contact x y) (ha : Aligned x y) :
    Canonical x y := by
  have hx := hd x y h ha
  obtain ⟨hy,hu⟩ := second hd h ha hx
  have hh := hy.support hu
  have h₁ := hy.1
  have h₂ := hy.2
  rw [flip_at] at h₁ h₂
  let A := phasePair (y (1,0)) (x (2,0))
  let B := phasePair (y (0,1)) (x (0,2))
  refine ⟨A,B,phase_unit h₂ hx.2,phase_unit h₁ hx.1,?_⟩
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
  have he (z : ℂ) : (Real.sqrt 2 : ℂ)*z*(Real.sqrt 2 : ℂ)⁻¹ = z := by field_simp
  have hy' : (A ⊗ₖ B) *ᵥ canonicalVec1 = y := by
    funext ⟨i,j⟩
    unfold A B
    rw [phase_act]
    have hs (i j : Fin 3) (ha : (i,j) ≠ (0,1)) (hb : (i,j) ≠ (1,0)) : y (i,j)=0 := by
      let g : Fin 3 → Fin 3 := ![0,2,1]
      have gi (i) : g (g i) = i := by fin_cases i <;> rfl
      have hz := hh (g i) (g j)
      rw [flip_at] at hz
      change _ → _ → y (g (g i),g (g j)) = 0 at hz
      rw [gi,gi] at hz
      apply hz <;> intro heq
      · apply ha
        have e := congrArg (Prod.map g g) heq
        simp only [Prod.map_apply,gi] at e
        exact e
      · apply hb
        have e := congrArg (Prod.map g g) heq
        simp only [Prod.map_apply,gi] at e
        exact e
    fin_cases i <;> fin_cases j <;> norm_num [canonicalVec1,he] <;>
      exact (hs _ _ (by decide) (by decide)).symm
  have hx' : (A ⊗ₖ B) *ᵥ canonicalVec2 = x := by
    funext ⟨i,j⟩
    unfold A B
    rw [phase_act]
    fin_cases i <;> fin_cases j <;> norm_num [canonicalVec2,he] <;>
      exact (hx.support h.frame.le _ _ (by decide) (by decide)).symm
  rw [Matrix.mul_add,Matrix.add_mul,proj_conj,proj_conj,hy',hx',add_comm]

end RankTwo
end OpenQuantumProblem15
