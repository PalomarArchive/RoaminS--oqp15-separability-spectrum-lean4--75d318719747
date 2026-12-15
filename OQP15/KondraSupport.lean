module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.KondraClosed
public import OQP15.PPTBoundary

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Kondra
open PurityContact GurvitsBarnum.Contr
variable {m : ℕ}

theorem kill_positive {ι : Type} [Fintype ι] {G P : Matrix ι ι ℂ} (hg : G.PosSemidef) (hp : P.PosSemidef)
    (ht : (G*P).trace.re ≤ 0) : G*P = 0 := by
  obtain ⟨r,x,rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hp
  simp only [Matrix.mul_sum,mul_vecMulVec,trace_sum,trace_vecMulVec,Complex.re_sum] at ht
  have hn (i) : 0 ≤ (G *ᵥ x i ⬝ᵥ star (x i)).re := by
    rw [dotProduct_comm]
    exact (Complex.nonneg_iff.mp (hg.dotProduct_mulVec_nonneg _)).1
  have he (i) : G *ᵥ x i = 0 := by
    apply hg.dotProduct_mulVec_zero_iff.mp
    have hh := Complex.nonneg_iff.mp (hg.dotProduct_mulVec_nonneg (x i))
    have hi := (Finset.single_le_sum (s:=Finset.univ) (f:=fun a =>
      (G *ᵥ x a ⬝ᵥ star (x a)).re) (fun a _ => hn a) (Finset.mem_univ i)).trans ht
    rw [dotProduct_comm] at hi
    exact Complex.ext (le_antisymm hi hh.1) hh.2.symm
  simp [Matrix.mul_sum,mul_vecMulVec,he]

theorem contraction_pos {G : Sq m} (hg : G.IsHermitian) (hb : Bdd 1 G) :
    (1-G).PosSemidef := by
  have hh : (1-G).IsHermitian := isHermitian_one.sub hg
  refine PosSemidef.of_dotProduct_mulVec_nonneg hh fun x => ?_
  rw [Complex.nonneg_iff]
  refine ⟨?_,(hh.im_star_dotProduct_mulVec_self _).symm⟩
  have hx := (Complex.re_le_norm _).trans (hb x x)
  rw [sub_mulVec,one_mulVec,dotProduct_sub,Complex.sub_re,← vn_sq]
  nlinarith

theorem det_pt_of_positive_witness {n : ℕ} {R W : State n m} (hr : IsPPT R)
    (hp : (partialTranspose W).PosSemidef) (ht : W.trace.re = 1)
    (hz : (W*R).trace.re ≤ 0) : (partialTranspose R).det = 0 := by
  by_contra hd
  have hh : (partialTranspose R * partialTranspose W).trace.re ≤ 0 := by
    rw [trace_mul_comm,pt_trace_pair]
    exact hz
  have hu : IsUnit (partialTranspose R) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
  have hc : partialTranspose W = 0 := by
    apply hu.mul_right_inj.mp
    rw [mul_zero]
    exact kill_positive hr hp hh
  have eq : (partialTranspose W).trace.re = 1 := ht
  simp [hc] at eq

end Kondra

end OpenQuantumProblem15
