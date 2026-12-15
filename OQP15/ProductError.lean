module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.ProductDetection

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Maximal
open PurityContact Compress

variable {n m : ℕ}

noncomputable def generator (e X : Vec n m) (z d : ℝ) :=
  (((-(z/(d*(d+1)))):ℝ):ℂ) • plane e X + ((d⁻¹:ℝ):ℂ) • turn e X

noncomputable def correction (e X T : Vec n m) (z d : ℝ) :=
  let Q := partialTranspose (proj T)
  let G := generator e X z d
  ((d:ℂ)^2)⁻¹ • ((z:ℂ) • Q - G * Q * star (spin e X z d) - Q * star G)

theorem spin_expand (e X : Vec n m) {z d : ℝ} (hd : 0 < d) (he : d^2 = 1+z^2) :
    spin e X z d = 1 + (z:ℂ) • generator e X z d := by
  have ha : d⁻¹-1 = z * (-(z/(d*(d+1)))) := by
    field_simp
    linarith
  have hb : z/d = z * d⁻¹ := div_eq_mul_inv _ _
  rw [spin,motion,ha,hb,generator,smul_add,smul_smul,smul_smul,Complex.ofReal_mul,
    Complex.ofReal_mul,add_assoc]

theorem error_identity (e X T : Vec n m) (w : ℝ) {z d : ℝ}
    (hd : 0 < d) (he : d^2 = 1+z^2) :
    errorTerm (spin e X z d) d ((w:ℂ) • T) =
      (z*w*w) • correction e X T z d := by
  let Q := partialTranspose (proj T)
  let G := generator e X z d
  let U := spin e X z d
  have hu : U = 1 + (z:ℂ) • G := spin_expand e X hd he
  have hu' : star U = 1 + (z:ℂ) • star G := by
    rw [hu,star_add,star_one,star_smul,Complex.star_def,Complex.conj_ofReal]
  have hc : U * Q * star U =
      Q + (z:ℂ) • (Q * star G) + (z:ℂ) • (G * Q * star U) := by
    conv_lhs => lhs; lhs; rw [hu]
    rw [Matrix.add_mul,Matrix.one_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul]
    conv_lhs => lhs; rw [hu',Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul]
  rw [errorTerm,proj_scale,pt_smul,Matrix.mul_smul,Matrix.smul_mul]
  change ((w:ℂ)^2) • Q - ((d:ℂ)^2)⁻¹ • (((w:ℂ)^2) • (U * Q * star U)) =
    (z*w*w) • (((d:ℂ)^2)⁻¹ • ((z:ℂ) • Q - G * Q * star U - Q * star G))
  rw [hc]
  have hd0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have he' : (d:ℂ)^2 = 1+(z:ℂ)^2 := by exact_mod_cast he
  ext i j : 2
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Complex.real_smul,
    Complex.ofReal_mul,smul_eq_mul]
  field_simp
  rw [he']
  ring

end Maximal
end OpenQuantumProblem15
