module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleSlope
public import OQP15.TriangleBudget

@[expose] public section

/- OQP15.TriangleSesqui -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

noncomputable def pairT (W : Big) (u v : V) :=
  minorT (block W (e 0) (e 0)) (block W u v) (block W (e 0) v) (block W u (e 0))
noncomputable def pairN (W : Big) (u v : V) := gaussian (pairT W u v)

theorem block_mix (W : Big) (u v x y : V) (z t : ℂ) (i j) :
    block W (u+z • v) (x+t • y) i j =
      block W u x i j + t*block W u y i j +
      star z*block W v x i j + star z*t*block W v y i j := by
  simp only [block,bracket,star_add,star_smul,mulVec_add,Matrix.mulVec_smul,
    add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

theorem pairT_mix (W : Big) (u v : V) (z : ℂ) :
    minors W (u+z • v) = pairT W u u + z • pairT W u v +
      star z • pairT W v u + (star z*z) • pairT W v v := by
  funext i j k l
  have he (r t) : block W (e 0) (u+z • v) r t =
      block W (e 0) u r t + z*block W (e 0) v r t := by
    simpa using block_mix W (e 0) (e 0) u v 0 z r t
  have hf (r t) : block W (u+z • v) (e 0) r t =
      block W u (e 0) r t + star z*block W v (e 0) r t := by
    simpa using block_mix W u v (e 0) (e 0) z 0 r t
  simp only [minors,pairT,minorT,tensor,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    block_mix,he,hf]
  ring

theorem gaussian_add (T S : Tensor) : gaussian (T+S) = gaussian T + gaussian S := by
  simp only [gaussian,Pi.add_apply,Finset.sum_add_distrib]
  ring

theorem gaussian_scale (T : Tensor) (z : ℂ) : gaussian (z • T) = z*gaussian T := by
  simp only [gaussian,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,mul_add]

theorem N_mix (W : Big) (u v : V) (z : ℂ) :
    N W (u+z • v) = N W u + (z*pairN W u v).re +
      (star z * pairN W v u).re + Complex.normSq z * N W v := by
  unfold N
  rw [pairT_mix]
  simp only [gaussian_add,gaussian_scale,Complex.add_re,Complex.star_def,
    Complex.conj_mul',Complex.normSq_eq_norm_sq,← Complex.ofReal_pow,Complex.re_ofReal_mul]
  rfl

theorem sideVec_mix (W : Big) (u v : V) (z : ℂ) :
    sideVec W (u+z • v) (u+z • v) = sideVec W u u + z • sideVec W u v +
      star z • sideVec W v u + (star z*z) • sideVec W v v := by
  funext i
  simp only [sideVec,erase,slice,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  by_cases hi : i=0
  · simp [hi]
  simp only [ite_eq_right hi,mulVec,dotProduct,block_mix,add_mul,Finset.sum_add_distrib,
    Finset.mul_sum,mul_assoc]

end Triangle

end OpenQuantumProblem15

end

/- OQP15.TriangleFourier -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr
noncomputable def F (W : Big) (u v : V) (z : ℂ) := sideVec W (u+z • v) (u+z • v)

theorem side_combine (hu : Side u) (hv : Side v) (z : ℂ) : Side (u+z • v) := by
  rw [Side,Pi.add_apply,Pi.smul_apply,hu,hv,smul_zero,add_zero]

theorem N_sum (W : Big) (u v : V) (z : ℂ) :
    N W (u+z • v) + N W (u+(-z) • v) = 2*(N W u + Complex.normSq z*N W v) := by
  rw [N_mix,N_mix,star_neg,neg_mul,neg_mul,Complex.neg_re,Complex.neg_re,
    Complex.normSq_neg]
  ring

theorem extract (W : Big) (u v : V) (r : ℝ) :
    ((4*r:ℝ):ℂ) • sideVec W u v =
    F W u v r - F W u v (-r) + (-Complex.I) •
      (F W u v (Complex.I*r) - F W u v (-(Complex.I*r))) := by
  funext i
  simp only [F,sideVec_mix,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    star_neg,star_mul,imag_star,real_star,Complex.ofReal_mul,Complex.ofReal_ofNat]
  linear_combination 2*(r:ℂ)*(sideVec W u v i - sideVec W v u i)*Complex.I_sq

theorem vn_sub (x y : V) : vn (x-y) ≤ vn x + vn y := by
  have h := vn_add_le x ((-1:ℂ) • y)
  rw [vn_smul,norm_neg,norm_one,one_mul,neg_one_smul,← sub_eq_add_neg] at h
  exact h

theorem four_norm (W : Big) (u v : V) (r : ℝ) :
    4*|r| * vn (sideVec W u v) ≤
      (vn (F W u v r) + vn (F W u v (-r))) +
      (vn (F W u v (Complex.I*r)) + vn (F W u v (-(Complex.I*r)))) := by
  have he : ‖((4*r:ℝ):ℂ)‖ = 4*|r| := by rw [Complex.norm_real,Real.norm_eq_abs,abs_mul]; norm_num
  rw [← he,← vn_smul,extract]
  refine (vn_add_le _ _).trans (add_le_add (vn_sub _ _) ?_)
  rw [vn_smul,norm_neg,Complex.norm_I,one_mul]
  exact vn_sub _ _

theorem slope_sum (hw : IsProductPositive W) (ht : Top W) (hu : Side u) (hv : Side v)
    (z : ℂ) : 4*slopeR*peak W*(vn (F W u v z) + vn (F W u v (-z))) ≤
      2*(N W u + Complex.normSq z*N W v) := by
  rw [← N_sum,mul_add]
  exact add_le_add (slope_bound hw ht (side_combine hu hv _))
    (slope_bound hw ht (side_combine hu hv _))

end Triangle

end OpenQuantumProblem15

end

/- OQP15.TriangleCross -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr

theorem scalar_disc (a b c : ℝ) (hc : 0 ≤ c) (h : ∀ t : ℝ, 0 ≤ a + b*t + c*t^2) :
    b^2 ≤ 4*a*c := by
  rcases hc.eq_or_lt with he|he
  · subst c
    have hh := OrbitVariation.slope (u:=a) (v:=b) fun t => by
      simpa only [zero_mul,add_zero,mul_comm t b] using h t
    simp [hh]
  have hh := mul_nonneg (by positivity : 0 ≤ 4*c) (h (-b/(2*c)))
  field_simp at hh
  linarith

theorem cross_bound (hw : IsProductPositive W) (ht : Top W)
    (hu : Side u) (hv : Side v) (r : ℝ) :
    4*slopeR*peak W*vn (sideVec W u v)*r ≤ N W u + r^2*N W v := by
  have hc : 0 ≤ 4*slopeR*peak W := mul_nonneg (by have := slope_pos; positivity) (peak_nonneg hw)
  have he := mul_le_mul_of_nonneg_left (four_norm W u v r) hc
  have ha := slope_sum hw ht hu hv (r:ℂ)
  have hb := slope_sum hw ht hu hv (Complex.I*r)
  rw [Complex.normSq_ofReal] at ha
  rw [map_mul,Complex.normSq_I,one_mul,Complex.normSq_ofReal] at hb
  have hg := mul_le_mul_of_nonneg_left (le_abs_self r)
    (mul_nonneg hc (vn_nonneg (sideVec W u v)))
  linarith only [ha,hb,he,hg]

theorem cross_energy (hw : IsProductPositive W) (ht : Top W)
    (hu : Side u) (hv : Side v) :
    (peak W)^2*vn (sideVec W u v)^2 ≤ 3/2*N W u*N W v := by
  have hh := scalar_disc (N W u) (-(4*slopeR*peak W*vn (sideVec W u v))) (N W v)
    (N_nonneg hw ht hv) (fun t => by linarith only [cross_bound hw ht hu hv t])
  rw [neg_sq,mul_pow,mul_pow,slope_sq] at hh
  linarith

theorem row_energy (hw : IsProductPositive W) (ht : Top W)
    (hu : Side u) (hv : Side v) (he : N W u + N W v ≤ budget W) :
    (peak W)^2*(vn (sideVec W u u)^2 + vn (sideVec W u v)^2) ≤ (budget W)^2/2 := by
  have hh := Tube.fourier_cost (N W u) (N W v)
  have hb := pow_le_pow_left₀ (add_nonneg (N_nonneg hw ht hu) (N_nonneg hw ht hv)) he 2
  linarith only [hb,hh,cross_energy hw ht hu hv,slope_energy hw ht hu]

end Triangle

end OpenQuantumProblem15

end

/- OQP15.TriangleVariance -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr

noncomputable def Lr (W : Big) (u v : V) :=
  (pairN W u v).re+(pairN W v u).re
noncomputable def Li (W : Big) (u v : V) :=
  -(pairN W u v).im+(pairN W v u).im

theorem N_expand (W : Big) (u v : V) (x y : ℝ) :
    N W (u+((⟨x,y⟩:ℂ)) • v) =
    N W u + Lr W u v*x + Li W u v*y + (x^2+y^2)*N W v := by
  rw [N_mix,Lr,Li]
  simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.normSq_apply]
  ring

theorem N_variance (hw : IsProductPositive W) (ht : Top W) (hu : Side u) (hv : Side v) :
    (Lr W u v)^2 + (Li W u v)^2 ≤ 4*N W u*N W v := by
  let d := (Lr W u v)^2+(Li W u v)^2
  have hd : 0 ≤ d := by unfold d; positivity
  have h (t : ℝ) : 0 ≤ N W u + d*t + (d*N W v)*t^2 := by
    have hh := N_nonneg hw ht (side_combine hu hv (⟨Lr W u v*t,Li W u v*t⟩:ℂ))
    rw [N_expand] at hh
    unfold d
    linarith only [hh]
  have hp := N_nonneg hw ht hu
  have hq := N_nonneg hw ht hv
  rcases hd.eq_or_lt with he|he
  · change d ≤ _
    rw [← he]
    positivity
  apply le_of_mul_le_mul_left _ he
  linarith only [scalar_disc _ _ _ (mul_nonneg hd hq) h]

theorem N_four (hw : IsProductPositive W) (ht : Top W) (hu : Side u) (hv : Side v) :
    (N W (u+(1:ℂ) • v))^2 + (N W (u+(-1:ℂ) • v))^2 +
    (N W (u+Complex.I • v))^2 + (N W (u+(-Complex.I) • v))^2 ≤
      4*((N W u+N W v)^2 + 2*N W u*N W v) := by
  have h (z : ℂ) : N W (u+z • v) =
      N W u + Lr W u v*z.re + Li W u v*z.im + (z.re^2+z.im^2)*N W v :=
    N_expand W u v z.re z.im
  simp only [h,Complex.one_re,Complex.one_im,Complex.neg_re,Complex.neg_im,
    Complex.I_re,Complex.I_im]
  linarith only [N_variance hw ht hu hv]

end Triangle

end OpenQuantumProblem15

end

/- OQP15.TriangleParseval -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr
theorem para (x y : V) :
    vn (x+y)^2 + vn (x-y)^2 = 2*(vn x^2+vn y^2) := by
  simp only [vn_sq,star_add,star_sub,add_dotProduct,sub_dotProduct,dotProduct_add,
    dotProduct_sub,Complex.add_re,Complex.sub_re]
  ring

theorem parity (W : Big) (u v : V) (z : ℂ) (hz : star z*z=1) :
    vn (F W u v z)^2 + vn (F W u v (-z))^2 = 2*(vn (sideVec W u u + sideVec W v v)^2 +
    vn (z • sideVec W u v + star z • sideVec W v u)^2) := by
  rw [← para]
  have h1 : F W u v z = sideVec W u u + sideVec W v v +
      (z • sideVec W u v + star z • sideVec W v u) := by
    rw [F,sideVec_mix,hz,one_smul]
    abel
  have h2 : F W u v (-z) = sideVec W u u + sideVec W v v -
      (z • sideVec W u v + star z • sideVec W v u) := by
    rw [F,sideVec_mix,star_neg,neg_mul_neg,hz,one_smul,neg_smul,neg_smul]
    abel
  rw [h1,h2]

theorem parseval (W : Big) (u v : V) :
    vn (F W u v 1)^2 + vn (F W u v (-1))^2 +
    vn (F W u v Complex.I)^2 + vn (F W u v (-Complex.I))^2 =
    4*(vn (sideVec W u u + sideVec W v v)^2 + vn (sideVec W u v)^2 +
      vn (sideVec W v u)^2) := by
  rw [add_assoc (_+_),parity W u v 1 (by simp),parity W u v Complex.I
    (by rw [imag_star,neg_mul,Complex.I_mul_I,neg_neg]),star_one,one_smul,one_smul,
    imag_star,neg_smul,← sub_eq_add_neg,← smul_sub,vn_smul,Complex.norm_I,one_mul]
  linarith only [para (sideVec W u v) (sideVec W v u)]

theorem vn_margin (x y : V) : vn x^2 + vn y^2 ≤ vn (x+y)^2 + 2*vn x*vn y := by
  have h := pow_le_pow_left₀ (vn_nonneg (x-y)) (vn_sub x y) 2
  linarith only [h,para x y]

end Triangle

end OpenQuantumProblem15

end

/- OQP15.TriangleLeak -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr

theorem diag_product (hw : IsProductPositive W) (ht : Top W) (hu : Side u) (hv : Side v) :
    peak W^2 * vn (sideVec W u u)*vn (sideVec W v v) ≤ 3/8*N W u*N W v := by
  have ha := slope_bound hw ht hu
  have hb := slope_bound hw ht hv
  have hc : 0 ≤ 4*slopeR*peak W := mul_nonneg (by have := slope_pos; positivity) (peak_nonneg hw)
  have he := mul_le_mul ha hb (mul_nonneg hc (vn_nonneg _)) (N_nonneg hw ht hu)
  rw [mul_mul_mul_comm,← sq,mul_pow,slope_sq] at he
  linarith

theorem phase_energy (hw : IsProductPositive W) (ht : Top W) (hu : Side u) (hv : Side v) :
    peak W^2*(vn (sideVec W u u + sideVec W v v)^2 + vn (sideVec W u v)^2 +
      vn (sideVec W v u)^2) ≤ 3/8*((N W u+N W v)^2 + 2*N W u*N W v) := by
  have h (z : ℂ) : peak W^2 * vn (F W u v z)^2 ≤ 3/8*N W (u+z • v)^2 :=
    slope_energy hw ht (side_combine hu hv z)
  have he := congrArg (fun t : ℝ => peak W^2*t) (parseval W u v)
  linarith only [he,h 1,h (-1),h Complex.I,h (-Complex.I),N_four hw ht hu hv]

noncomputable def energy (W : Big) (u v : V) :=
  vn (sideVec W u u)^2 + vn (sideVec W u v)^2 +
  vn (sideVec W v u)^2 + vn (sideVec W v v)^2

theorem frob_energy (hw : IsProductPositive W) (ht : Top W) (hu : Side u) (hv : Side v)
    (he : N W u + N W v ≤ budget W) :
    peak W^2 * energy W u v ≤ 3/4 * budget W^2 := by
  have h1 := mul_le_mul_of_nonneg_left (vn_margin (sideVec W u u) (sideVec W v v))
    (sq_nonneg (peak W))
  have h2 := pow_le_pow_left₀ (add_nonneg (N_nonneg hw ht hu) (N_nonneg hw ht hv)) he 2
  unfold energy
  linarith only [h1,h2,diag_product hw ht hu hv,phase_energy hw ht hu hv,
    sq_nonneg (N W u - N W v)]

theorem budget_add (W : Big) (ht : W.trace = 1) : budget W + budget (rev W) =
    1 - (W*W).trace.re := by
  have hh := congrArg Complex.re (paired W)
  rw [ht,one_pow] at hh
  norm_num [Complex.mul_re] at hh
  unfold budget
  linarith

end Triangle

end OpenQuantumProblem15

end

/- OQP15.TriangleSideMass -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr
abbrev Vec9 := Vec 3 3
noncomputable def corner (x : Vec9) : Vec9 := fun p =>
  if p.1=0 ∨ p.2=0 then 0 else x p

noncomputable def lineV (x : Vec9) (i : I) : V := fun j => x (i,j)
noncomputable abbrev along (u : V) := Pair.prod (e 0) u
noncomputable abbrev across (u : V) := Pair.prod u (e 0)

theorem vn_total {α : Type} [Fintype α] (x : α → ℂ) : vn x ^ 2 = ∑ i, ‖x i‖^2 := by
  rw [vn_sq,dotProduct,Complex.re_sum]
  simp only [Pi.star_apply,Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,
    Complex.ofReal_re]

theorem vn_unit {α : Type} [Fintype α] {x : α → ℂ} (h : star x ⬝ᵥ x = 1) : vn x = 1 := by
  have he := vn_sq x
  rw [h,Complex.one_re] at he
  nlinarith [vn_nonneg x]

theorem side_axis {i : I} (hi : i ≠ 0) : Side (e i) := by
  simp [Side,e,axis,Ne.symm hi]

theorem side_entries (W : Big) (hu : Side u) (v : V) (i : I) :
    sideVec W u v i = star u ⬝ᵥ lineV (corner (W *ᵥ along v)) i := by
  by_cases hi : i=0
  · simp [sideVec,erase,hi,lineV,corner,dotProduct]
  have hx := side_pair W u v (side_axis hi)
  have he : star (e i) ⬝ᵥ sideVec W u v = sideVec W u v i := by
    simp [e,axis,dotProduct,Pi.single_apply,ite_mul,apply_ite (star : ℂ → ℂ)]
  rw [← he,hx,L]
  have hh (X : Vec9) : star (Pair.prod (e i) u) ⬝ᵥ X = star u ⬝ᵥ lineV X i := by
    simp [dotProduct,Fintype.sum_prod_type,Pair.prod,e,axis,Pi.single_apply,
      apply_ite (star : ℂ → ℂ),ite_mul,Finset.sum_ite_irrel,lineV]
  rw [hh]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j=0
  · rw [hj,Pi.star_apply,hu,star_zero,zero_mul,zero_mul]
  simp [lineV,corner,hi,hj,along]

theorem basis_side (hU : U ∈ unitaryGroup _ ℂ) (h0 : U *ᵥ e 0 = e 0)
    {i : I} (hi : i ≠ 0) : Side (U *ᵥ e i) := by
  have hh := Schmidt.isometry hU (e 0) (e i)
  rw [h0,unit_drop,unit_drop] at hh
  exact hh.trans (side_axis hi)

theorem expand_vn (hU : U ∈ unitaryGroup _ ℂ) (h0 : U *ᵥ e 0 = e 0)
    (hx : Side x) : vn x^2 = ‖star (U *ᵥ e 1) ⬝ᵥ x‖^2 + ‖star (U *ᵥ e 2) ⬝ᵥ x‖^2 := by
  have he (i) : star (U *ᵥ e i) ⬝ᵥ x = (Uᴴ *ᵥ x) i := by
    rw [star_mulVec,← dotProduct_mulVec]
    simp [e,axis,dotProduct,Pi.single_apply,ite_mul,apply_ite (star : ℂ → ℂ)]
  have hw : Uᴴ ∈ unitaryGroup _ ℂ := by
    change star U ∈ unitaryGroup _ ℂ
    rw [mem_unitaryGroup_iff,star_star,mem_unitaryGroup_iff'.mp hU]
  have hz := he 0
  rw [h0,unit_drop,hx] at hz
  have hm : vn (Uᴴ *ᵥ x)^2 = vn x^2 := by rw [vn_sq,Schmidt.isometry hw,vn_sq]
  rw [← hm,vn_total,he,he,Fin.sum_univ_three,← hz,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add]

end Triangle

end OpenQuantumProblem15

end

/- OQP15.TriangleControl -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr

theorem side_mass (W : Big) (hU : U ∈ unitaryGroup _ ℂ) (h0 : U *ᵥ e 0 = e 0) (u : V) :
    vn (corner (W *ᵥ along u))^2 = vn (sideVec W (U *ᵥ e 1) u)^2 +
      vn (sideVec W (U *ᵥ e 2) u)^2 := by
  let X := corner (W *ᵥ along u)
  have he : vn X^2 = ∑ i, vn (lineV X i)^2 := by
    simp only [vn_total,Fintype.sum_prod_type,lineV]
  rw [he,vn_total,vn_total,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [side_entries W (basis_side hU h0 (by decide : (1:I)≠0)),
    side_entries W (basis_side hU h0 (by decide : (2:I)≠0))]
  exact expand_vn hU h0 (show Side (lineV X i) by simp [Side,X,corner,lineV])

theorem control (hw : IsProductPositive W) (ht : Top W)
    (hu : Side u) (hu' : star u ⬝ᵥ u = 1) :
    peak W^2 * vn (corner (W *ᵥ along u))^2 ≤ budget W^2 / 2 := by
  obtain ⟨U,hU,h0,h1⟩ := send_side hu hu'
  have hv := basis_side hU h0 (by decide : (2:I)≠0)
  rw [side_mass W hU h0,h1]
  have he := budget_pair hw hU h0
  rw [h1] at he
  have hh := Tube.fourier_cost (N W u) (N W (U *ᵥ e 2))
  have hb := pow_le_pow_left₀ (add_nonneg (N_nonneg hw ht hu) (N_nonneg hw ht hv)) he 2
  linarith only [hb,hh,cross_energy hw ht hv hu,slope_energy hw ht hu]

noncomputable def spill (W : Big) :=
  vn (corner (W *ᵥ along (e 1)))^2 + vn (corner (W *ᵥ along (e 2)))^2

theorem spill_bound (hw : IsProductPositive W) (ht : Top W) :
    peak W^2 * spill W ≤ 3/4 * budget W^2 := by
  have hu : (1 : M) ∈ unitaryGroup _ ℂ := Submonoid.one_mem _
  have he := budget_pair hw hu (one_mulVec _)
  rw [one_mulVec,one_mulVec] at he
  have hf := frob_energy hw ht (side_axis (by decide : (1:I)≠0))
    (side_axis (by decide : (2:I)≠0)) he
  unfold energy at hf
  unfold spill
  simp only [side_mass W hu (one_mulVec _),one_mulVec]
  linarith only [hf]

end Triangle

end OpenQuantumProblem15

end
