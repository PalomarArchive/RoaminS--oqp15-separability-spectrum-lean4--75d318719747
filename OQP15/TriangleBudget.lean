module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleGaussian
public import OQP15.TriangleDirectional

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

noncomputable def area (A : M) (u v : V) :=
  bracket A u u * bracket A v v - bracket A u v * bracket A v u

theorem area_sum (A : M) :
    defect A A = 2*(area A (e 0) (e 1) + area A (e 0) (e 2) + area A (e 1) (e 2)) := by
  simp only [area,axis_bracket,defect,Matrix.trace,Matrix.diag,Matrix.mul_apply,
    Fin.sum_univ_three]
  ring

theorem area_rotate (U A : M) (i j) :
    area (Uᴴ*A*U) (e i) (e j) = area A (U *ᵥ e i) (U *ᵥ e j) := by
  simp only [area,move_bracket]

theorem defect_rotate (hu : U ∈ unitaryGroup _ ℂ) (A : M) :
    defect (Uᴴ*A*U) (Uᴴ*A*U) = defect A A := by
  have he := wick_unit hu A A
  have ht : (Uᴴ*A*U).trace = A.trace := by
    rw [trace_mul_cycle,show U*Uᴴ = 1 from mem_unitaryGroup_iff.mp hu,one_mul]
  rw [wick,wick,ht] at he
  rw [defect,defect,ht,add_left_cancel he]

theorem area_pair (ha : A.PosSemidef) (hu : U ∈ unitaryGroup _ ℂ)
    (h0 : U *ᵥ e 0 = e 0) :
    2*((area A (e 0) (U *ᵥ e 1)).re + (area A (e 0) (U *ᵥ e 2)).re) ≤
      (defect A A).re := by
  have hh := area_sum (Uᴴ*A*U)
  rw [defect_rotate hu,area_rotate,area_rotate,area_rotate,h0] at hh
  have he := congrArg Complex.re hh
  norm_num [Complex.mul_re] at he
  have h : 0 ≤ (area A (U *ᵥ e 1) (U *ᵥ e 2)).re := minor_pos ha _ _
  linarith

noncomputable def budget (W : Big) := (total W).re/2

theorem area_eval (W : Big) (u x : V) :
    quartic (minors W u) x = area (eval W x) (e 0) u := by
  simp only [minors,minor_eval,area,block_pair,same]
  rfl

theorem budget_pair (hw : IsProductPositive W) (hu : U ∈ unitaryGroup _ ℂ)
    (h0 : U *ᵥ e 0 = e 0) :
    N W (U *ᵥ e 1) + N W (U *ᵥ e 2) ≤ budget W := by
  let T := minors W (U *ᵥ e 1)
  let S := minors W (U *ᵥ e 2)
  have he (x) : (quartic (T+S+(T+S)) x).re ≤ (quartic (defectT W) x).re := by
    have hh : quartic (T+S+(T+S)) x = quartic T x + quartic S x +
        (quartic T x + quartic S x) := by
      simp only [quartic,Pi.add_apply,mul_add,Finset.sum_add_distrib]
    simp only [hh,T,S,area_eval,Complex.add_re,defect_eval]
    linarith only [area_pair (psd hw x) hu h0]
  have ht := gaussian_le he
  have hg : gaussian (T+S+(T+S)) = gaussian T + gaussian S + (gaussian T + gaussian S) := by
    simp only [gaussian,Pi.add_apply,Finset.sum_add_distrib]
    ring
  simp only [hg,gaussian_defect,Complex.add_re] at ht
  change (gaussian T).re + (gaussian S).re ≤ (total W).re/2
  linarith

end Triangle

end OpenQuantumProblem15
