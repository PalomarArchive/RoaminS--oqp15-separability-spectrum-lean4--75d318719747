module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleBladeCost

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr
variable {X Y Z : Vec9} {r t b : ℝ} {D : Big} {w : Idx → ℝ}

noncomputable def arm (q : V) : V := ![0,q 0,q 1]
noncomputable def negV (q : V) : Vec9 := blade (arm q) + q 2 • antisym

theorem arm_side (q : V) : Side (arm q) := rfl

theorem negV_nonzero (q : V) (hq : q ≠ 0) : negV q ≠ 0 := by
  intro he
  have hh (i j : I) := congrFun he (i,j)
  have ha := hh 0 1
  have hb := hh 0 2
  have hc := hh 1 2
  simp [negV,blade,arm,mid,along,across,Pair.prod,e,axis,antisym,center] at ha hb hc
  apply hq
  funext i
  fin_cases i <;> simp [ha,hb,hc]

theorem negV_add (q p : V) : negV (q+p) = negV q + negV p := by
  have he : arm (q+p) = arm q + arm p := by
    funext i
    fin_cases i <;> simp [arm]
  funext i
  simp only [negV,blade,mid,along,across,he,Pair.prod,Pi.add_apply,Pi.neg_apply,
    Pi.smul_apply,smul_eq_mul]
  ring

theorem negV_smul (q : V) (z : ℂ) : negV (z • q) = z • negV q := by
  have he : arm (z • q) = z • arm q := by
    funext i
    fin_cases i <;> simp [arm]
  funext i
  simp only [negV,blade,mid,along,across,he,Pair.prod,Pi.add_apply,Pi.neg_apply,
    Pi.smul_apply,smul_eq_mul]
  ring

noncomputable def screen (D : Big) : V →ₗ[ℂ] (J → ℂ) where
  toFun q := fun i => (Dᴴ *ᵥ negV q) (0,i.castSucc)
  map_add' q p := by
    funext i
    simp [negV_add,mulVec_add]
  map_smul' z q := by
    funext i
    simp [negV_smul,Matrix.mulVec_smul]

theorem meet (D : Big) : ∃ q : V, q ≠ 0 ∧
    (Dᴴ *ᵥ negV q) (0,0)=0 ∧ (Dᴴ *ᵥ negV q) (0,1)=0 := by
  have hn : ¬ Function.Injective (screen D) := by
    intro hi
    have hh := LinearMap.finrank_le_finrank_of_injective hi
    simp [J,V,I] at hh
  rw [← LinearMap.ker_eq_bot] at hn
  obtain ⟨q,hq,he⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  change screen D q = 0 at hq
  exact ⟨q,he,congrFun hq 0,congrFun hq 1⟩

end Triangle

end OpenQuantumProblem15
