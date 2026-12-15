module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleFour

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr
variable {X Y Z : Vec9} {r t b : ℝ} {D : Big} {w : Idx → ℝ}

theorem raised_min (W : Big) (hx : Tail X) :
    (raised (coreW W) X).trace.re^2 ≤ 4*F2 (raised (coreW W) X) := by
  apply supported_min <;> simp [raised,coreW,masked,cutV,Pair.prod,proj,vecMulVec,hx.1,hx.2]

theorem four_lower (hw : IsProductPositive W) (hx : Tail X) :
    - (coreW W).trace.re/2 * vn X^2 ≤ qf W X := by
  let H := coreW W
  have ha := core_bp hw
  have hp : 0 ≤ H.trace.re := by
    rw [← blockTr_sum]
    exact Finset.sum_nonneg fun i _ => blockTr_pos ha i
  rw [← core_form hx]
  change -H.trace.re/2 * vn X^2 ≤ qf H X
  rcases hp.eq_or_lt with hz|hh
  · have hc : Bdd H.trace.re H :=
      GurvitsBarnum.norm_dot_mulVec_le_of_sum_norm_sq_le H hp (F2_bp ha)
    have he := hc X X
    rw [← hz,zero_mul,zero_mul] at he
    rw [qf,norm_le_zero_iff.mp he,← hz]
    simp
  by_cases hn : vn X = 0
  · have he : X = 0 := by unfold vn at hn; simpa using hn
    simp [he,qf,vn]
  have he : 0 < (vn X)^2 := sq_pos_of_ne_zero hn
  have hg := raised_min W hx
  rw [raised_trace,raised_square ha.1] at hg
  have hf : F2 H ≤ H.trace.re^2 := F2_bp ha
  apply le_of_mul_le_mul_left _ (mul_pos he hh)
  change (2 * vn X^2 * H.trace.re)^2 ≤ 4*((vn X^2)^2*F2 H +
    2*vn X^2*H.trace.re*qf H X + H.trace.re^2*(vn X^2)^2) at hg
  linarith only [hg,mul_le_mul_of_nonneg_left hf (sq_nonneg (vn X^2))]

theorem core_lower (hw : IsProductPositive W) (hr : W.trace = 1) (hx : Tail X) :
    -(1-peak W)/2 * vn X^2 ≤ qf W X := by
  have hh := four_lower hw hx
  rw [core_trace W hr] at hh
  linarith only [hh,mul_nonneg (width_pos hw) (sq_nonneg (vn X))]

end Triangle

end OpenQuantumProblem15
