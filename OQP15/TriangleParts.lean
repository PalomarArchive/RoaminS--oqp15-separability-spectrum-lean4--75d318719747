module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleJoint
public import OQP15.TriangleCircleMix

@[expose] public section

/- OQP15.TriangleSpread -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr
noncomputable abbrev leg (W : Big) (i : I) := piece W 0 i *ᵥ e 0
noncomputable abbrev rayX (W : Big) (i : I) := piece W i 0 *ᵥ e 0
noncomputable abbrev plane (a b : ℝ) := duo (e 1) (e 2) a b

theorem joint_leg (W : Big) (a b : ℝ) :
    joint W (e 0) (plane a b) *ᵥ e 0 = duo (leg W 1) (leg W 2) a b := by
  unfold leg
  rw [← joint_axes W 0 1,← joint_axes W 0 2]
  have he : joint W (e 0) (plane a b) = (a:ℂ) • joint W (e 0) (e 1) +
      (b:ℂ) • joint W (e 0) (e 2) := by
    ext i j : 2
    simp only [joint,plane,duo,block,bracket,Matrix.add_apply,Matrix.smul_apply,
      mulVec_add,Matrix.mulVec_smul,dotProduct_add,dotProduct_smul,smul_eq_mul]
  rw [he,add_mulVec,smul_mulVec,smul_mulVec]
  rfl

theorem joint_ray (W : Big) (a b : ℝ) :
    joint W (plane a b) (e 0) *ᵥ e 0 = duo (rayX W 1) (rayX W 2) a b := by
  unfold rayX
  rw [← joint_axes W 1 0,← joint_axes W 2 0]
  have he : joint W (plane a b) (e 0) = (a:ℂ) • joint W (e 1) (e 0) +
      (b:ℂ) • joint W (e 2) (e 0) := by
    ext i j : 2
    simp only [joint,plane,duo,block,bracket,Matrix.add_apply,Matrix.smul_apply,
      star_add,star_smul,add_dotProduct,smul_dotProduct,smul_eq_mul,real_star]
  rw [he,add_mulVec,smul_mulVec,smul_mulVec]
  rfl

theorem plane_sum (W : Big) (a b : ℝ) (he : a^2+b^2=1) :
    (joint W (plane a b) (plane a b)).trace.re +
    (joint W (plane (-b) a) (plane (-b) a)).trace.re = blockTr W 1 + blockTr W 2 := by
  have hh : joint W (plane a b) (plane a b) + joint W (plane (-b) a) (plane (-b) a) =
      piece W 1 1 + piece W 2 2 := by
    rw [← joint_axes W 1 1,← joint_axes W 2 2]
    ext i j : 2
    simp only [joint,plane,duo,block,bracket,Matrix.add_apply,star_add,star_smul,mulVec_add,
      Matrix.mulVec_smul,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,real_star,Complex.ofReal_neg,star_neg]
    have h : (a:ℂ)^2+(b:ℂ)^2=1 := by exact_mod_cast he
    linear_combination (star (e 1) ⬝ᵥ piece (rev W) i j *ᵥ e 1 +
      star (e 2) ⬝ᵥ piece (rev W) i j *ᵥ e 2) * h
  rw [← Complex.add_re,← trace_add,hh,trace_add,Complex.add_re]
  rfl

end Triangle

end OpenQuantumProblem15

end

/- OQP15.TriangleSpokes -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr

theorem aligned (a b c d t u : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (he : a^2*u^2 = b^2*t^2)
    (hf : a^2+c^2 = t^2) (hg : b^2+d^2 = u^2) :
    (a+b)^2+(c+d)^2 = (t+u)^2 := by
  have hh : (a*d)^2 = (b*c)^2 := by linear_combination he - b^2 * hf + a^2 * hg
  have hi : a*d=b*c := by nlinarith only [hh,mul_nonneg ha hd,mul_nonneg hb hc]
  have hj : (a*b+c*d)^2 = (t*u)^2 := by
    linear_combination (b^2+d^2)*hf + t^2*hg - (a*d-b*c)*hi
  have hk : a*b+c*d=t*u := by
    nlinarith only [hj,add_nonneg (mul_nonneg ha hb) (mul_nonneg hc hd),mul_nonneg ht hu]
  linarith

noncomputable def tau (W : Big) := Real.sqrt (vn (leg W 1)^2 + vn (leg W 2)^2)
noncomputable def xi (W : Big) := Real.sqrt (vn (rayX W 1)^2 + vn (rayX W 2)^2)

theorem tau_sq (W : Big) : tau W ^2 = vn (leg W 1)^2 + vn (leg W 2)^2 :=
  Real.sq_sqrt (by positivity)
theorem xi_sq (W : Big) : xi W ^2 = vn (rayX W 1)^2 + vn (rayX W 2)^2 :=
  Real.sq_sqrt (by positivity)

theorem spokes (hw : IsProductPositive W) (ht : Top W) (hr : W.trace = 1) :
    (tau W + xi W)^2 ≤ blockTr W 0 * (1-blockTr W 0) := by
  let f := fun a b => vn (duo (leg W 1) (leg W 2) a b)
  let g := fun a b => vn (duo (rayX W 1) (rayX W 2) a b)
  have he (a b : ℝ) : (f a b + g a b)^2 ≤ blockTr W 0 * (joint W (plane a b) (plane a b)).trace.re := by
    have hs : Side (plane a b) := by simp [Side,plane,duo,e,axis]
    have hh := mixed_bound hw ht hs
    rw [joint_leg,joint_ray] at hh
    exact hh
  obtain ⟨a,b,hab,heq⟩ := duo_balance (leg W 1) (leg W 2) (rayX W 1) (rayX W 2)
  rw [← tau_sq,← xi_sq] at heq
  have hf : f a b ^2 + f (-b) a ^2 = tau W ^2 := (duo_cost _ _ a b hab).trans (tau_sq W).symm
  have hg : g a b ^2 + g (-b) a ^2 = xi W ^2 := (duo_cost _ _ a b hab).trans (xi_sq W).symm
  have hh := add_le_add (he a b) (he (-b) a)
  have ht' := blockTr_sum W
  rw [Fin.sum_univ_three,hr,Complex.one_re] at ht'
  rw [aligned (f a b) (g a b) (f (-b) a) (g (-b) a) _ _ (vn_nonneg _) (vn_nonneg _)
    (vn_nonneg _) (vn_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) heq hf hg,
    ← mul_add,plane_sum W a b hab,show blockTr W 1 + blockTr W 2 = 1-blockTr W 0 by linarith] at hh
  exact hh

end Triangle

end OpenQuantumProblem15

end

/- OQP15.TriangleCost -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr

theorem col0 (A : M) (i : I) : (A *ᵥ e 0) i = A i 0 := by
  simp [mulVec,dotProduct,e,axis,Pi.single_apply,mul_ite]

theorem along_axis (W : Big) (i : I) (p) : (W *ᵥ along (e i)) p = W p (0,i) := by
  simp [along,Pair.prod,e,axis,mulVec,dotProduct,Fintype.sum_prod_type,Pi.single_apply,
    mul_ite]

theorem spill_entries (W : Big) :
    spill W = ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ‖W (i.succ,j.succ) (0,k.succ)‖^2 := by
  simp [spill,vn_total,corner,along_axis,Fintype.sum_prod_type,Fin.sum_univ_succ]
  ring

theorem side_cost (hw : IsProductPositive W) (ht : Top W) :
    tau W^2 + xi W^2 + spill W = F2 (piece W 0 1) + F2 (piece W 0 2) := by
  have he (i j : I) : ‖W (0,j) (i,0)‖ = ‖W (i,0) (0,j)‖ := by
    rw [← hw.1.apply,norm_star]
  have hz (i : I) (hi : i ≠ 0) : W (i,0) (0,0) = 0 := (first_order hw.1 ht).2 i hi
  rw [← F2_adj (piece W 0 1),← F2_adj (piece W 0 2),piece_star hw.1,piece_star hw.1,
    tau_sq,xi_sq,spill_entries]
  simp only [leg,rayX,vn_total,col0,F2,piece,Fin.sum_univ_three,Fin.sum_univ_two,he]
  norm_num [hz 1 (by decide),hz 2 (by decide)]
  ring

noncomputable def eps (W : Big) := 1 - (W*W).trace.re
noncomputable def limit (W : Big) := blockTr W 0 * (1 - blockTr W 0)

theorem side_bounds (hw : IsProductPositive W) (ht : Top W) (hr : W.trace = 1) :
    limit W - eps W/2 + peak W*flank W ≤ tau W^2 + xi W^2 + spill W ∧
    tau W^2 + xi W^2 + spill W ≤ limit W := by
  have he := debt_slice (by decide : 0 < 3) hw hr 0
  have hh := flank_debt hw ht
  have h0 := blockTr_sum W
  rw [Fin.sum_univ_three,hr,Complex.one_re] at h0
  have hf := Finset.add_sum_erase Finset.univ (debt W 0) (Finset.mem_univ 0)
  rw [Fin.sum_univ_three] at hf
  have hg : debt W 0 1 + debt W 0 2 = limit W - (F2 (piece W 0 1) + F2 (piece W 0 2)) := by
    unfold limit debt
    linear_combination blockTr W 0 * h0
  rw [side_cost hw ht]
  unfold eps
  constructor
  · linarith only [he,hh,hf,hg]
  linarith only [hg,debt_nn (by decide : 0 < 3) hw 0 1,debt_nn (by decide : 0 < 3) hw 0 2]

theorem corner_product (hw : IsProductPositive W) (ht : Top W) (hr : W.trace = 1) :
    4*tau W*xi W + 2*peak W*flank W ≤ eps W + 2*spill W := by
  have hh : (tau W + xi W)^2 ≤ limit W := spokes hw ht hr
  linarith only [hh,(side_bounds hw ht hr).1]

end Triangle

end OpenQuantumProblem15

end

/- OQP15.TriangleFlip -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr

theorem rev_top (ht : Top W) : Top (rev W) := by
  intro x y hx hy
  rw [rev_L]
  exact ht y x hy hx

theorem rev_peak (W : Big) : peak (rev W) = peak W := rfl
theorem rev_eps (W : Big) : eps (rev W) = eps W := by
  rw [eps,← Schmidt.rev_mul,Schmidt.rev_trace]
  rfl

theorem rev_xi (hw : IsProductPositive W) (ht : Top W) : xi (rev W) = xi W := by
  simp only [xi,vn_total,rayX,col0,piece,rev,Prod.swap,Fin.sum_univ_three]
  congr 1
  have hh := first_order hw.1 ht
  norm_num [hh.1 1 (by decide),hh.1 2 (by decide),hh.2 1 (by decide),hh.2 2 (by decide)]
  ring

theorem rev_tau (hw : IsProductPositive W) (ht : Top W) : tau (rev W) = tau W := by
  have he (i j : I) : ‖W (i,0) (0,j)‖ = ‖W (0,j) (i,0)‖ := by
    rw [← hw.1.apply,norm_star]
  have hz (i : I) (hi : i ≠ 0) : W (0,0) (i,0) = 0 := by
    rw [← hw.1.apply,(first_order hw.1 ht).2 i hi,star_zero]
  have hz' (i : I) (hi : i ≠ 0) : W (0,i) (0,0) = 0 := (first_order hw.1 ht).1 i hi
  simp only [tau,vn_total,leg,col0,piece,rev,Prod.swap,Fin.sum_univ_three,he]
  congr 1
  norm_num [hz 1 (by decide),hz 2 (by decide),hz' 1 (by decide),hz' 2 (by decide)]
  ring

noncomputable def G2 (W : Big) := spill W + spill (rev W)
noncomputable def width (W : Big) := flank W + flank (rev W)

theorem combined_product (hw : IsProductPositive W) (ht : Top W) (hr : W.trace = 1) :
    4*tau W*xi W + peak W*width W ≤ eps W + G2 W := by
  have hh := corner_product (rev_bp hw) (rev_top ht) ((Schmidt.rev_trace W).trans hr)
  rw [rev_xi hw ht,rev_tau hw ht,rev_peak,rev_eps] at hh
  unfold G2 width
  linarith only [hh,corner_product hw ht hr]

theorem budget_nn (hw : IsProductPositive W) : 0 ≤ budget W :=
  div_nonneg (total_nonneg hw) (by norm_num)

theorem G2_bound (hw : IsProductPositive W) (ht : Top W) (hr : W.trace = 1) :
    peak W^2 * G2 W ≤ 3/4 * eps W^2 := by
  have hh := spill_bound (rev_bp hw) (rev_top ht)
  rw [rev_peak] at hh
  rw [G2,eps,← budget_add W hr]
  linarith only [hh,spill_bound hw ht,mul_nonneg (budget_nn hw) (budget_nn (rev_bp hw))]

theorem combined_cost (hw : IsProductPositive W) (ht : Top W) (hr : W.trace = 1) :
    peak W*(1-peak W) + (1-peak W)*width W/2 - width W^2/2 - eps W/2 - G2 W/2 ≤
    tau W^2 + xi W^2 := by
  have hh := (side_bounds (rev_bp hw) (rev_top ht) ((Schmidt.rev_trace W).trans hr)).1
  rw [rev_xi hw ht,rev_tau hw ht,rev_peak,rev_eps] at hh
  have ha := (side_bounds hw ht hr).1
  have he (Q : Big) : limit Q = (peak Q + flank Q)*(1-peak Q-flank Q) := by
    unfold limit flank
    ring
  rw [he,rev_peak] at hh
  rw [he] at ha
  unfold width G2
  linarith only [ha,hh,mul_nonneg (flank_pos hw) (flank_pos (rev_bp hw))]

end Triangle

end OpenQuantumProblem15

end

/- OQP15.TriangleCore -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr

noncomputable def cutV : V := fun i => if i=0 then 0 else 1
noncomputable def coreW (W : Big) := masked W cutV cutV

theorem core_bp (hw : IsProductPositive W) : IsProductPositive (coreW W) :=
  masked_bp hw _ _

theorem core_trace (W : Big) (hr : W.trace = 1) :
    (coreW W).trace.re = 1 - peak W - width W := by
  have he := congrArg Complex.re hr
  simp only [Matrix.trace,diag,Fintype.sum_prod_type,Fin.sum_univ_three,Complex.add_re,
    Complex.one_re] at he
  simp [coreW,masked,cutV,Pair.prod,Matrix.trace,Fintype.sum_prod_type,Fin.sum_univ_three,
    peak,width,flank_eq,rev]
  linarith

noncomputable def rowF (W : Big) := ∑ i, F2 (piece W 0 i)

theorem row_upper (hw : IsProductPositive W) (ht : Top W) (hr : W.trace = 1) :
    rowF W ≤ peak W + flank W - 2*peak W*flank W := by
  have hd := flank_debt hw ht
  have he := (side_bounds hw ht hr).2
  rw [side_cost hw ht] at he
  rw [rowF,Fin.sum_univ_three]
  unfold debt at hd
  unfold limit at he
  have hi : peak W + flank W = blockTr W 0 := by unfold flank; ring
  linarith only [hd,he,hi]

theorem F2_bp (hw : IsProductPositive W) : F2 W ≤ W.trace.re ^ 2 := by
  rw [← F2_trace,hw.1.eq]
  exact bp_frobenius_sq_le_trace_sq W hw

theorem F2_head (hw : IsProductPositive W) (ht : Top W) :
    ∑ i, ∑ j, ‖W (i,j) (0,0)‖^2 = peak W^2 + xi W^2 := by
  have hh : W (0,0) (0,0) = (peak W:ℂ) := by rw [← peak_value hw.1,product_entry]
  have hz (i : I) (hi : i ≠ 0) : W (0,i) (0,0) = 0 := (first_order hw.1 ht).1 i hi
  simp only [xi_sq,rayX,vn_total,col0,piece,Fin.sum_univ_three,hh,hz 1 (by decide),hz 2 (by decide)]
  simp [Complex.norm_real,Real.norm_eq_abs,add_assoc]

end Triangle

end OpenQuantumProblem15

end

/- OQP15.TriangleParts -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

noncomputable def costR (W : Big) (i j : I) := ∑ p, ‖W (i,j) p‖^2

theorem rowF_eq (W : Big) : rowF W = ∑ j, costR W 0 j := by
  simp only [rowF,F2,piece,costR,Fintype.sum_prod_type]
  rw [Finset.sum_comm]

theorem rowF_flip (W : Big) : rowF (rev W) = ∑ i, costR W i 0 := by
  rw [rowF_eq]
  exact Finset.sum_congr rfl fun i _ =>
    (Equiv.prodComm _ _).sum_comp (fun j => ‖W (i,0) j‖^2)

theorem rows_split (W : Big) :
    F2 W + costR W 0 0 = rowF W + rowF (rev W) +
    ∑ i : Fin 2, ∑ j : Fin 2, costR W i.succ j.succ := by
  have he : F2 W = ∑ i, ∑ j, costR W i j := Fintype.sum_prod_type _
  rw [he,rowF_eq,rowF_flip]
  simp only [Fin.sum_univ_succ]
  ring

theorem costR_head (hw : IsProductPositive W) (ht : Top W) :
    costR W 0 0 = peak W^2 + xi W^2 := by
  rw [← F2_head hw ht,costR,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← hw.1.apply,norm_star]

theorem rows_tail (hw : IsProductPositive W) (ht : Top W) :
    ∑ i : Fin 2, ∑ j : Fin 2, costR W i.succ j.succ =
      F2 (coreW W) + G2 W + xi W^2 := by
  have hh := first_order hw.1 ht
  rw [G2,spill_entries,spill_entries,xi_sq]
  simp only [costR,Fintype.sum_prod_type,F2,coreW,masked,cutV,Pair.prod,rev,Prod.swap,
    rayX,vn_total,col0,piece,Fin.sum_univ_succ]
  norm_num [hh.2 1 (by decide),hh.2 2 (by decide)]
  ring

theorem width_bound (hw : IsProductPositive W) (ht : Top W) (hr : W.trace = 1) :
    width W * (1-width W) ≤ eps W + G2 W := by
  have ha := rows_split W
  rw [costR_head hw ht,rows_tail hw ht,← F2_trace W,hw.1.eq] at ha
  have hb := row_upper (rev_bp hw) (rev_top ht) ((Schmidt.rev_trace W).trans hr)
  rw [rev_peak] at hb
  have hc := F2_bp (core_bp hw)
  rw [core_trace W hr] at hc
  unfold width at hc
  unfold width eps
  linarith only [ha,hb,hc,row_upper hw ht hr]

end Triangle

end OpenQuantumProblem15

end
