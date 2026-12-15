module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.ProductCross

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Maximal
open PurityContact Compress

variable {n m : ℕ}

noncomputable def spin (e X : Vec n m) (z d : ℝ) :=
  motion e X (d⁻¹-1) (z/d)

theorem spin_unitary {e X : Vec n m} (h : Frame e X) {z d : ℝ}
    (hd : 0 < d) (he : d^2 = 1+z^2) :
    spin e X z d ∈ unitaryGroup _ ℂ := by
  apply motion_unitary h
  field_simp
  nlinarith only [he]

theorem spin_center {e X : Vec n m} (h : Frame e X) (z d : ℝ) :
    spin e X z d *ᵥ e = (d:ℂ)⁻¹ • (e + (z:ℂ) • X) := by
  simp only [spin,motion,plane,turn,add_mulVec,sub_mulVec,smul_mulVec,one_mulVec,dy_vec,
    h.le,h.rl,one_smul,zero_smul,add_zero,sub_zero]
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_sub,Complex.ofReal_div,
    Complex.ofReal_inv,Complex.ofReal_one]
  ring

theorem proj_conj (v : Vec n m) (U : State n m) :
    U * proj v * star U = proj (U *ᵥ v) := by
  rw [proj,proj,mul_vecMulVec,vecMulVec_mul,star_mulVec]
  rfl

theorem proj_scale (v : Vec n m) (a : ℝ) :
    proj ((a:ℂ) • v) = ((a:ℂ)^2) • proj v := by
  ext i j : 2
  simp only [proj,vecMulVec_apply,Matrix.smul_apply,Pi.star_apply,Pi.smul_apply,smul_eq_mul,
    star_mul,Complex.star_def,Complex.conj_ofReal]
  ring

theorem pt_expand (i : Fin n) (j : Fin m) (t : Vec n m) (a : ℝ) :
    partialTranspose (proj (center i j + (a:ℂ) • t)) =
      proj (center i j) + (a:ℂ) • crossing i j t +
        ((a:ℂ)^2) • partialTranspose (proj t) := by
  have he : proj (center i j + (a:ℂ) • t) =
      proj (center i j) + (a:ℂ) • (dy (center i j) t + dy t (center i j)) +
        ((a:ℂ)^2) • proj t := by
    ext k l : 2
    simp only [proj,dy,vecMulVec_apply,Pi.star_apply,Pi.add_apply,Matrix.add_apply,
      Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,star_mul,star_add,Complex.star_def,
      Complex.conj_ofReal]
    ring
  rw [he,pt_add,pt_add,pt_smul,pt_smul,pt_axis]
  rfl

theorem test_identity {i : Fin n} {j : Fin m} {X t : Vec n m}
    (hx : Far i j X) (ht : Far i j t) (hu : star X ⬝ᵥ X = 1) (z d : ℝ) (hd : 0 < d) :
    let e := center i j
    let U := spin e X z d
    (d:ℂ)^2 • (U * partialTranspose (proj (e + (((d^2)⁻¹:ℝ):ℂ) • t)) * star U) =
      proj (e + (z:ℂ) • X) + crossing i j t +
        ((d:ℂ)^2)⁻¹ • (U * partialTranspose (proj t) * star U) := by
  let e := center i j
  let U := spin e X z d
  have he : U * proj e * star U = ((d:ℂ)⁻¹)^2 • proj (e + (z:ℂ) • X) := by
    rw [proj_conj,show U *ᵥ e = _ from spin_center (far_frame hx hu) z d,
      ← Complex.ofReal_inv,proj_scale]
  have hc : U * crossing i j t * star U = crossing i j t := crossing_invariant hx ht _ _
  have hn := Complex.ofReal_ne_zero.mpr hd.ne'
  dsimp only
  rw [pt_expand,Matrix.mul_add,Matrix.mul_add,Matrix.add_mul,Matrix.add_mul,
    Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,he,hc,
    smul_add,smul_add,smul_smul,smul_smul,smul_smul,
    Complex.ofReal_inv,Complex.ofReal_pow,inv_pow,mul_inv_cancel₀ (pow_ne_zero 2 hn),one_smul,one_smul]
  congr 2
  field_simp

end Maximal
end OpenQuantumProblem15
