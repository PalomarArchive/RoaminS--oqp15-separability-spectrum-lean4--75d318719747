module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleFar

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr
variable {X Y Z : Vec9} {r t b : ℝ} {D : Big} {w : Idx → ℝ}

theorem supported_min {H : Big}
    (hs : H (0,0) (0,0)=0) (h1 : H (0,1) (0,1)=0) (h2 : H (0,2) (0,2)=0)
    (h3 : H (1,0) (1,0)=0) (h4 : H (2,0) (2,0)=0) :
    H.trace.re^2 ≤ 4*F2 H := by
  let d := fun i => (H i i).re
  have he (i) : d i ^ 2 ≤ ∑ j, ‖H i j‖^2 := by
    refine le_trans ?_ (Finset.single_le_sum (f:=fun j => ‖H i j‖^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i))
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  have hh : ∑ i, d i^2 ≤ F2 H := Finset.sum_le_sum fun i _ => he i
  have hd : H.trace.re = ∑ i, d i := by simp [d,Matrix.trace,Complex.re_sum]
  have h0 (a b c d : ℝ) : (a+b+c+d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
    linarith only [sq_nonneg (a-b),sq_nonneg (c-d),sq_nonneg (a+b-c-d)]
  rw [hd]
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 4))
  simpa [Fintype.sum_prod_type,Fin.sum_univ_three,d,hs,h1,h2,h3,h4,add_assoc] using
    h0 (d (1,1)) (d (1,2)) (d (2,1)) (d (2,2))

theorem proj_trace (X : Vec9) : (proj X).trace = ((vn X^2:ℝ):ℂ) := by
  rw [proj,trace_vecMulVec,dotProduct_comm,star_dot_self_eq]

theorem proj_eval (W : Big) (X : Vec9) : (W*proj X).trace.re = qf W X := by
  rw [proj,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  rfl

theorem proj_square (X : Vec9) : (proj X * proj X).trace.re = (vn X^2)^2 := by
  rw [proj_eval,qf,proj,vecMulVec_mulVec,dotProduct_smul]
  change ((star X ⬝ᵥ X) * (star X ⬝ᵥ X)).re = _
  rw [star_dot_self_eq,
    ← Complex.ofReal_mul,Complex.ofReal_re,sq (vn X^2)]

noncomputable def raised (W : Big) (X : Vec9) :=
  ((vn X^2:ℝ):ℂ) • W + (W.trace.re:ℂ) • proj X

theorem raised_trace (W : Big) (X : Vec9) :
    (raised W X).trace.re = 2*vn X^2*W.trace.re := by
  simp only [raised,trace_add,trace_smul,smul_eq_mul,proj_trace,Complex.add_re,
    Complex.re_ofReal_mul,Complex.ofReal_re]
  ring

theorem raised_square (hh : W.IsHermitian) (X : Vec9) :
    F2 (raised W X) = (vn X^2)^2*F2 W + 2*vn X^2*W.trace.re*qf W X +
      W.trace.re^2*(vn X^2)^2 := by
  rw [← F2_trace,raised,conjTranspose_add,conjTranspose_smul,conjTranspose_smul,
    real_star,real_star,hh.eq,(proj_hermitian _).eq]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,trace_add,
    trace_smul,smul_eq_mul,Complex.add_re,Complex.re_ofReal_mul,
    show qf (proj X) X = (vn X^2)^2 by rw [← proj_eval,proj_square],
    trace_mul_comm (proj X) W,proj_eval,show (W*W).trace.re = F2 W by rw [← F2_trace,hh.eq]]
  ring

end Triangle

end OpenQuantumProblem15
