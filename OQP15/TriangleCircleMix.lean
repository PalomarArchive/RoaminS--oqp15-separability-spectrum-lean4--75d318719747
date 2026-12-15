module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleControl

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr
noncomputable def duo (u v : V) (a b : ℝ) : V := (a:ℂ) • u + (b:ℂ) • v

theorem duo_cost (u v : V) (a b : ℝ) (he : a^2+b^2=1) :
    vn (duo u v a b)^2 + vn (duo u v (-b) a)^2 = vn u^2 + vn v^2 := by
  simp only [vn_sq,duo,star_add,star_smul,add_dotProduct,dotProduct_add,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,real_star,Complex.ofReal_neg,star_neg,
    ← Complex.add_re]
  congr 1
  have hh : (a:ℂ)^2+(b:ℂ)^2=1 := by exact_mod_cast he
  linear_combination (star u ⬝ᵥ u + star v ⬝ᵥ v) * hh

theorem duo_balance (u v x y : V) :
    ∃ a b : ℝ, a^2+b^2=1 ∧
      vn (duo u v a b)^2 * (vn x^2 + vn y^2) = vn (duo x y a b)^2 * (vn u^2 + vn v^2) := by
  let f := fun t : ℝ => vn (duo u v (Real.cos t) (Real.sin t))^2 * (vn x^2+vn y^2) -
    vn (duo x y (Real.cos t) (Real.sin t))^2 * (vn u^2+vn v^2)
  have hc : Continuous f := by
    unfold f
    simp only [vn_total,duo,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop
  have hd : f 0 + f (Real.pi/2) = 0 := by
    simp [f,duo]
    ring
  have he : ∃ t, f t = 0 := by
    have hh := Real.pi_div_two_pos.le
    rcases le_total (f 0) 0 with h|h
    · obtain ⟨t,_,ht⟩ := intermediate_value_Icc hh hc.continuousOn
        (show (0:ℝ) ∈ Set.Icc (f 0) (f (Real.pi/2)) from ⟨h,by linarith⟩)
      exact ⟨t,ht⟩
    obtain ⟨t,_,ht⟩ := intermediate_value_Icc' hh hc.continuousOn
      (show (0:ℝ) ∈ Set.Icc (f (Real.pi/2)) (f 0) from ⟨by linarith,h⟩)
    exact ⟨t,ht⟩
  obtain ⟨t,ht⟩ := he
  exact ⟨_,_,Real.cos_sq_add_sin_sq t,sub_eq_zero.mp ht⟩

end Triangle

end OpenQuantumProblem15
