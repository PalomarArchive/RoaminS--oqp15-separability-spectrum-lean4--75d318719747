module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleMinor
public import OQP15.PhaseMajor

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open Design

theorem cube (T : Tensor) :
    ∑ a : Labels I, quartic T (z a) =
      (Fintype.card (Labels I):ℂ) * (gaussian T - ∑ i, T i i i i) := by
  let F : Tensor := fun i j k l => T j i l k
  have he (a : Labels I) : quartic T (z a) =
      ∑ i, ∑ j, ∑ k, ∑ l, mon i j l k a * F i j k l := by
    unfold quartic
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    unfold mon F
    ring
  simp only [he]
  rw [RankThree.contraction,gaussian]
  change _ * ((_ + ∑ i, ∑ j, T j i i j) - _) = _
  rw [Finset.sum_comm (f:=fun i j => T j i i j)]

theorem axis_eval (T : Tensor) (i) : quartic T (e i) = T i i i i := by
  simp [quartic,e,axis,Pi.single_apply,ite_mul,mul_ite,
    apply_ite (star : ℂ → ℂ)]

theorem gaussian_pos {T : Tensor} (ht : ∀ x, 0 ≤ (quartic T x).re) :
    0 ≤ (gaussian T).re := by
  have ha := Finset.sum_nonneg (s:=Finset.univ) fun (a : Labels I) _ => ht (z a)
  have hb := Finset.sum_nonneg (s:=Finset.univ) fun i _ => ht (e i)
  rw [← Complex.re_sum,cube,← Complex.ofReal_natCast,Complex.re_ofReal_mul,
    Complex.sub_re,Complex.re_sum] at ha
  simp only [axis_eval] at hb
  exact hb.trans (sub_nonneg.mp (nonneg_of_mul_nonneg_right ha (by positivity)))

noncomputable def defectT (W : Big) : Tensor :=
  fun i j k l => defect (piece W i j) (piece W k l)

theorem gaussian_defect (W : Big) : gaussian (defectT W) = total W := rfl

theorem defect_eval (W : Big) (x : V) :
    quartic (defectT W) x = defect (eval W x) (eval W x) := by
  let X (i j : I) := (star (x i)*x j) • piece W i j
  have he : eval W x = ∑ p : I × I, X p.1 p.2 := by rw [Fintype.sum_prod_type]; rfl
  rw [he,defect_sum]
  simp only [Fintype.sum_prod_type,quartic,defectT]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [X,defect,trace_smul,Matrix.smul_mul,Matrix.mul_smul,smul_eq_mul]
  ring

theorem gaussian_le {T S : Tensor} (ht : ∀ x, (quartic T x).re ≤ (quartic S x).re) :
    (gaussian T).re ≤ (gaussian S).re := by
  have he : 0 ≤ (gaussian (S-T)).re := by
    apply gaussian_pos
    intro x
    have hh : quartic (S-T) x = quartic S x - quartic T x := by
      simp only [quartic,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
    rw [hh,Complex.sub_re]
    exact sub_nonneg.mpr (ht x)
  have hh : gaussian (S-T) = gaussian S - gaussian T := by
    simp only [gaussian,Pi.sub_apply,Finset.sum_sub_distrib]
    ring
  rw [hh,Complex.sub_re] at he
  exact sub_nonneg.mp he

end Triangle

end OpenQuantumProblem15
