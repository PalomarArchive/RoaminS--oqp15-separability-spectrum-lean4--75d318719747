module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleDerivative

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

theorem send_side (hx : Side x) (hu : star x ⬝ᵥ x = 1) :
    ∃ U ∈ unitaryGroup _ ℂ, U *ᵥ e 0 = e 0 ∧ U *ᵥ e 1 = x := by
  obtain ⟨U,hU,he,hf⟩ := Schmidt.align_unit (axis_unit (1 : I)) hu
  refine ⟨U,hU,hf _ ?_ ?_,he⟩
  · rw [Schmidt.flip,unit_drop]
    simp [axis]
  rw [Schmidt.flip,unit_drop,hx,star_zero]

theorem spin_linear (hh : W.IsHermitian) (ht : Top W)
    (hu : Side u) (hx : Side x) (h0 : U *ᵥ e 0 = e 0) (h1 : U *ᵥ e 1 = x) :
    (linear (spinT W u U)).re = 2*peak W*(L W x u (e 0) u).re := by
  have he : L W (e 0) (e 0) (e 0) u = 0 := by rw [← adj hh,drop_row hh ht hu,star_zero]
  have hf : L W (e 0) (e 0) x (e 0) = 0 := by rw [← adj hh,drop_col hh ht hx,star_zero]
  simp only [linear,spinT,minorT,tensor,Pi.sub_apply,spin_entry,h0,h1,he,hf,
    drop_row hh ht hu,drop_col hh ht hx,peak_value hh,mul_zero,zero_mul,sub_zero,
    add_zero,zero_add,← adj hh x u (e 0) u,Complex.add_re,Complex.re_ofReal_mul,
    Complex.star_def,Complex.conj_re]
  ring

theorem direction (hw : IsProductPositive W) (ht : Top W)
    (hu : Side u) (hx : Side x) (hx' : star x ⬝ᵥ x = 1) :
    0 ≤ N W u / 2 + slopeR*(2*peak W*(L W x u (e 0) u).re) := by
  obtain ⟨U,hU,h0,h1⟩ := send_side hx hx'
  have he := twelve_bound (spin_pos hw u U)
  rw [spin_val hU,spin_linear hw.1 ht hu hx h0 h1] at he
  exact he

noncomputable def slice (W : Big) (u v : V) : V := block W u v *ᵥ e 0
noncomputable def erase (x : V) : V := fun i => if i=0 then 0 else x i
noncomputable def sideVec (W : Big) (u v : V) := erase (slice W u v)

theorem sideVec_side (W : Big) (u v) : Side (sideVec W u v) :=
  by simp [Side,sideVec,erase]

theorem side_pair (W : Big) (u v : V) (hx : Side x) :
    star x ⬝ᵥ sideVec W u v = L W x u (e 0) v := by
  rw [← block_pair,bracket]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i=0
  · rw [hi,Pi.star_apply,hx,star_zero,zero_mul,zero_mul]
  simp [sideVec,erase,slice,hi]

end Triangle

end OpenQuantumProblem15
