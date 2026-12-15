module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.OrbitDual

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace OrbitWeight
open RankTwo

noncomputable def pieceCorr (a b i j k l : ℂ) (C h : ℝ) :=
  ip2 a b ((C:ℂ)*i+det2 i j k l*star l) (((C-h:ℝ):ℂ)*j-det2 i j k l*star k)

set_option maxHeartbeats 1500000 in
theorem mix_row (a b i j k l α β : ℂ) (C h : ℝ) :
    adjRow (α*i+β*a) (α*j+β*b) i j k l C h =
      ‖α‖^2 * adjRow i j i j k l C h + ‖β‖^2 * adjRow a b i j k l C h +
        2*bil β (pieceCorr a b i j k l C h*α) := by
  unfold adjRow width pieceCorr ip2 det2
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_ofNat,bil_cast,← Complex.mul_conj',Complex.star_def,map_add,map_mul,
    map_sub,starRingEnd_self_apply,Complex.conj_ofReal]
  ring

theorem mix_pair (a b c d i j k l δ α β : ℂ) (C h : ℝ) (hu : width i j+width k l=1) :
    adjRow (α*i+β*(a+δ)) (α*j+β*b) i j k l C h +
      adjRow (α*k+β*c) (α*l+β*d) i j k l C h =
      ‖α‖^2*(C-h*width j l+2*‖det2 i j k l‖^2) +
      ‖β‖^2*adjTotal a b c d i j k l δ C h+
        2*bil β (corr a b c d i j k l δ C h*α) := by
  have hs (u v : ℂ) : adjRow u v i j k l C h=adjRow u v k l i j C h := by
    unfold adjRow width
    ring
  have ht : det2 k l i j = -det2 i j k l := by unfold det2; ring
  have hy : adjRow i j i j k l C h+adjRow k l k l i j C h=C-h*width j l+2*‖det2 i j k l‖^2 := by
    have hz (u v : ℂ) : det2 u v u v=0 := by unfold det2; ring
    simp only [adjRow,hz,ht,norm_neg,width,norm_zero]
    unfold width at hu
    linear_combination C*hu
  have hc : corr a b c d i j k l δ C h =
      pieceCorr (a+δ) b i j k l C h+pieceCorr c d k l i j C h := by
    simp only [corr,pieceCorr,ip4,ht,neg_mul,neg_neg,sub_eq_add_neg]
  have had (z w : ℂ) : bil β ((z+w)*α)=bil β (z*α)+bil β (w*α) := by
    rw [add_mul,bil,mul_add,Complex.add_re]
    rfl
  rw [hs (α*k+β*c),mix_row,mix_row,hc,had,← hy,
    adjTotal,hs c d]
  unfold bil
  ring

end OrbitWeight
end OpenQuantumProblem15
