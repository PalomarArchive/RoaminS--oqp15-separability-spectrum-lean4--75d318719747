module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleVarianceGap
public import OQP15.TriangleRates

@[expose] public section

/- OQP15.TriangleRatesMatrix -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {D W : Big} {x y z : ℝ} {w : Idx → ℝ}

theorem gap_le (hw : IsProductPositive W) (ht : Top W) (hr : W.trace = 1) :
    peak W * width W ≤ eps W := by
  have he := (flank_debt hw ht).trans (debt_single (by decide : 0 < 3) hw hr 0)
  have ha := rev_bp hw
  have hh : 2*peak (rev W)*flank (rev W) ≤ eps (rev W) :=
    (flank_debt ha (rev_top ht)).trans
      (debt_single (by decide : 0 < 3) ha ((Schmidt.rev_trace W).trans hr) 0)
  rw [rev_eps,rev_peak] at hh
  unfold width
  unfold eps at *
  linarith

theorem spill_pos (W : Big) : 0 ≤ spill W := by unfold spill; positivity
theorem G2_pos (W : Big) : 0 ≤ G2 W := add_nonneg (spill_pos _) (spill_pos _)
theorem width_pos (hw : IsProductPositive W) : 0 ≤ width W :=
  add_nonneg (flank_pos hw) (flank_pos (rev_bp hw))
theorem tau_pos (W : Big) : 0 ≤ tau W := Real.sqrt_nonneg _
theorem xi_pos (W : Big) : 0 ≤ xi W := Real.sqrt_nonneg _

structure Shape (W : Big) : Prop where
  lower : 272/1000 < peak W
  upper : peak W ≤ 551/1000
  small : width W < 47/1000
  total : G2 W ≤ 112/10000
  cross : 410/1000 < tau W
  tiny : xi W < 272/10000
  split : peak W < 421/1000 ∨ (529/1000 < peak W ∧ xi W < 192/10000)

theorem shape (hw : IsProductPositive W) (ht : Top W) (hr : W.trace = 1)
    (hd : eps W ≤ 332/10000) (hc : peak W ≤ 551/1000)
    (hmin : ∀ i j, (1379/10000)^2 ≤ costR W i j)
    (hv : (peak W-4134/10000)*(5334/10000-peak W) ≤ xi W^2) : Shape W := by
  have hl := floor_peak hw ht hr hd
  have hs := width_pos hw
  have hp := G2_pos W
  have he : 0 ≤ eps W := (mul_nonneg (peak_nonneg hw) hs).trans (gap_le hw ht hr)
  have hb := (G2_bound hw ht hr).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he hd 2) (by norm_num))
  have hg := spill_rate hl.le hp hb
  have hs' := narrow hl.le hs hg ((gap_le hw ht hr).trans hd)
    ((width_bound hw ht hr).trans (add_le_add hd le_rfl))
  have hi : 2*(1379/10000)^2 ≤ width W^2 + tau W^2 + G2 W := by
    refine (tau_test hw ht hmin).trans (add_le_add (add_le_add ?_ le_rfl) ?_)
    · exact pow_le_pow_left₀ (flank_pos hw) (le_add_of_nonneg_right (flank_pos (rev_bp hw))) 2
    exact le_add_of_nonneg_right (spill_pos _)
  have ht' : 4*tau W*xi W ≤ 332/10000+G2 W := by
    linarith only [combined_product hw ht hr,hd,mul_nonneg (peak_nonneg hw) hs]
  have hi' : peak W*(1-peak W) + (1-peak W)*width W/2 - width W^2/2 -
      (332/10000)/2 - G2 W/2 ≤ tau W^2 + xi W^2 := by
    linarith only [combined_cost hw ht hr,hd]
  obtain ⟨h1,h2⟩ := exchange hl.le hc (tau_pos W) (xi_pos W) hs hs'.le hg hi ht' hi'
  exact ⟨hl,hc,hs',hg,h1,h2,dichotomy hc (tau_pos W) (xi_pos W) h2 hs hs'.le hp hb ht' hi' hv⟩

theorem model_shape (h : Near x y z w) (hD : D ∈ unitaryGroup _ ℂ)
    (hw : IsProductPositive (modelW D w)) (ht : Top (modelW D w)) : Shape (modelW D w) := by
  have he := envelope x y z h.hx h.hy h.hz h.total w h.mass h.near D hD hw
  exact shape hw ht (model_trace hD h.mass)
    ((model_eps hD w).le.trans (he.2.1.trans he.2.2.le))
    ((peak_ceiling h hD).trans h.ceiling) (peak_cost h hD hw) (peak_variance h hD hw ht)

end Triangle

end OpenQuantumProblem15

end

/- OQP15.TriangleSchurRates -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {c s g h u k a b j d m : ℝ}

theorem schur_slice (hc : a ≤ c) (hc' : c ≤ b) (ha : 0 < a) (hb : b + d < 5334/10000)
    (hd : 0 ≤ d) (hs : 0 ≤ s) (hs' : s ≤ 47/1000) (hg : 0 ≤ g) (hk : 0 ≤ k)
    (hu : u^2 ≤ (272/10000)^2) (hm : 0 ≤ m) (hm' : 3*b/2-1/2 ≤ m)
    (hj : (332/10000)^2/2 ≤ a^2*j)
    (hd' : 166/10000 + (272/10000)^2 + (47/1000)^2/2 + 3*j/4 + 47/1000*m ≤ a*d)
    (hgap : (272/10000)^2 + j < (5334/10000-b)*(5334/10000-b-d))
    (h1 : c^2*g ≤ 3/4*(332/10000)^2) (h2 : c^2*k ≤ (332/10000)^2/2)
    (he : c*(h-c) ≤ 166/10000 + u^2 + s^2/2 + g/2 + s*(3*c/2-1/2)) :
    h < 5334/10000 ∧ u^2+k < (5334/10000-c)*(5334/10000-h) := by
  have hh := pow_le_pow_left₀ ha.le hc 2
  have hj' : k ≤ j := le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right hh hk).trans
    (h2.trans hj)) (by positivity)
  have hg' : g ≤ 3*j/2 := by
    apply le_of_mul_le_mul_left _ (show 0 < a^2 by positivity)
    linarith only [mul_le_mul_of_nonneg_right hh hg,h1,hj]
  have hl := mul_le_mul_of_nonneg_left (show 3*c/2-1/2 ≤ m by linarith) hs
  have hx : h-c ≤ d := by
    apply le_of_mul_le_mul_left _ (ha.trans_le hc)
    linarith only [he,hu,pow_le_pow_left₀ hs hs' 2,hg',hl,mul_le_mul_of_nonneg_right hs' hm,
      hd',mul_le_mul_of_nonneg_right hc hd]
  refine ⟨by linarith,?_⟩
  apply ((add_le_add hu hj').trans_lt hgap).trans_le
  exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)

theorem schur_rates (hc : 272/1000 ≤ c) (hc' : c ≤ 421/1000)
    (hs : 0 ≤ s) (hs' : s ≤ 47/1000) (hg : 0 ≤ g) (hk : 0 ≤ k)
    (hu : u^2 ≤ (272/10000)^2)
    (h1 : c^2*g ≤ 3/4*(332/10000)^2) (h2 : c^2*k ≤ (332/10000)^2/2)
    (he : c*(h-c) ≤ 166/10000 + u^2 + s^2/2 + g/2 + s*(3*c/2-1/2)) :
    h < 5334/10000 ∧ u^2+k < (5334/10000-c)*(5334/10000-h) := by
  rcases le_total c (340/1000) with hB|h340
  · exact schur_slice (d:=91/1000) (j:=75/10000) (m:=10/1000) hc hB (by norm_num)
      (by norm_num) (by norm_num) hs hs' hg hk hu (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) h1 h2 he
  rcases le_total c (380/1000) with hB|h380
  · exact schur_slice (d:=75/1000) (j:=48/10000) (m:=70/1000) h340 hB (by norm_num)
      (by norm_num) (by norm_num) hs hs' hg hk hu (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) h1 h2 he
  rcases le_total c (405/1000) with hB|h405
  · exact schur_slice (d:=70/1000) (j:=39/10000) (m:=108/1000) h380 hB (by norm_num)
      (by norm_num) (by norm_num) hs hs' hg hk hu (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) h1 h2 he
  have hB := hc'
  exact schur_slice (d:=68/1000) (j:=34/10000) (m:=132/1000) h405 hB (by norm_num)
    (by norm_num) (by norm_num) hs hs' hg hk hu (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) h1 h2 he

end Triangle

end OpenQuantumProblem15

end

/- OQP15.TriangleTest -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr
noncomputable def qf (W : Big) (X : Vec9) := (star X ⬝ᵥ W *ᵥ X).re

theorem qf_scale (W : Big) (X : Vec9) (z : ℂ) : qf W (z • X) = ‖z‖^2 * qf W X := by
  rw [qf,star_smul,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,Complex.re_ofReal_mul]
  rfl

theorem qf_pair (W : Big) (X Y : Vec9) :
    qf W (X+Y) + qf W (X-Y) = 2*(qf W X + qf W Y) := by
  simp only [qf,star_add,star_sub,mulVec_add,mulVec_sub,add_dotProduct,sub_dotProduct,
    dotProduct_add,dotProduct_sub,Complex.add_re,Complex.sub_re]
  ring

theorem test_four (hw : IsProductPositive W) (u v : V) (a b : ℂ) :
    0 ≤ qf W (Pair.prod u v) + qf W (a • along v + b • across u) + ‖a*b‖^2*peak W := by
  let X := Pair.prod u v
  let Y := a • along v + b • across u
  let Z := (a*b) • Pair.prod (e 0) (e 0)
  have he (z : ℂ) : 0 ≤ qf W ((X+z^2 • Z)+z • Y) := by
    have hh : X + z^2 • Z + z • Y =
        Pair.prod (u+(z*a) • e 0) (v+(z*b) • e 0) := by
      funext i
      simp only [X,Y,Z,along,across,Pair.prod,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [hh]
    exact hw.2 _ _
  have hh (z : ℂ) : 0 ≤ qf W (X+z^2 • Z) + qf W (z • Y) := by
    have hf := he (-z)
    rw [neg_sq,neg_smul,← sub_eq_add_neg] at hf
    linarith only [hf,he z,qf_pair W (X+z^2 • Z) (z • Y)]
  have hp := hh 1
  have hm := hh Complex.I
  rw [one_pow,one_smul,one_smul] at hp
  rw [Complex.I_sq,neg_one_smul,← sub_eq_add_neg,qf_scale W Y,Complex.norm_I,one_pow,one_mul] at hm
  have hz : qf W Z = ‖a*b‖^2 * peak W := by
    rw [show Z = (a*b) • Pair.prod (e 0) (e 0) from rfl,qf_scale]
    change _ * (L W (e 0) (e 0) (e 0) (e 0)).re = _
    rw [product_entry]
    rfl
  change 0 ≤ qf W X + qf W Y + _
  linarith only [hp,hm,hz,qf_pair W X Z]

theorem unbounded_scale (a b : ℝ) (h : ∀ t : ℝ, 0 ≤ a+t^2*b) : 0 ≤ b := by
  by_contra! hb
  have ha := h 0
  norm_num at ha
  have hk : 0 ≤ (a+1)/(-b) := div_nonneg (by positivity) (neg_nonneg.mpr hb.le)
  have hh := h (Real.sqrt ((a+1)/(-b)))
  rw [Real.sq_sqrt hk,div_neg,neg_mul,div_mul_cancel₀ _ hb.ne] at hh
  linarith

end Triangle

end OpenQuantumProblem15

end

/- OQP15.TriangleHessian -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr

theorem hessian (hw : IsProductPositive W) (ht : Top W) (u v : V) :
    qf W (along v + across u) ≤ peak W * vn (along v + across u)^2 := by
  let D := (peak W:ℂ) • (1:Big) - W
  have hd : IsProductPositive D := upper_bp hw.1 ht
  have hz : peak D = 0 := by
    simp [peak,D]
  have hh : 0 ≤ qf D (along v + across u) := by
    apply unbounded_scale (qf D (Pair.prod u v))
    intro t
    have he := test_four hd u v t t
    rw [hz,mul_zero,add_zero,← smul_add,qf_scale,Complex.norm_real,Real.norm_eq_abs,sq_abs] at he
    exact he
  rw [qf,show D = (peak W:ℂ) • (1:Big) - W from rfl,sub_mulVec,smul_mulVec,one_mulVec,
    dotProduct_sub,dotProduct_smul,smul_eq_mul,Complex.sub_re,Complex.re_ofReal_mul,← vn_sq] at hh
  exact sub_nonneg.mp hh

theorem prod_dot (u v x y : V) :
    star (Pair.prod u v) ⬝ᵥ Pair.prod x y = (star u ⬝ᵥ x)*(star v ⬝ᵥ y) := by
  simp only [Pair.prod,dotProduct,Fintype.sum_prod_type,Pi.star_apply,star_mul,
    Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem middle_norm (hu : Side u) (v : V) :
    vn (along v + across u)^2 = vn v^2 + vn u^2 := by
  have hh : star (e 0) ⬝ᵥ u = 0 := (unit_drop u).trans hu
  have he : star u ⬝ᵥ e 0 = 0 := by rw [Schmidt.flip,hh,star_zero]
  simp only [vn_sq,along,across,star_add,add_dotProduct,dotProduct_add,prod_dot,hh,he,
    show star (e 0) ⬝ᵥ e 0 = 1 from axis_unit _,one_mul,mul_one,zero_mul,add_zero,zero_add,
    Complex.add_re]

noncomputable def link (W : Big) (u v : V) := L W (e 0) v u (e 0)

theorem middle_val (hw : IsProductPositive W) (u v : V) :
    qf W (along v + across u) = qf W (along v) + qf W (across u) + 2*(link W u v).re := by
  have hh : (star (across u) ⬝ᵥ W *ᵥ along v).re = (link W u v).re := by
    change (L W u (e 0) (e 0) v).re = _
    rw [← adj hw.1,Complex.star_def,Complex.conj_re]
    rfl
  simp only [qf,star_add,mulVec_add,add_dotProduct,dotProduct_add,Complex.add_re,hh]
  unfold link L
  unfold along across
  ring

end Triangle

end OpenQuantumProblem15

end

/- OQP15.TriangleLink -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr

theorem turn_link (t : ℂ) : ∃ z : ℂ, ‖z‖=1 ∧ (z*t).re = ‖t‖ := by
  by_cases ht : t = 0
  · exact ⟨1,norm_one,by simp [ht]⟩
  have hn := norm_ne_zero_iff.mpr ht
  refine ⟨(‖t‖:ℂ)/t,?_,?_⟩
  · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),div_self hn]
  rw [div_mul_cancel₀ _ ht,Complex.ofReal_re]

theorem across_scale (z : ℂ) (u : V) : across (z • u) = z • across u := by
  funext i
  simp [across,Pair.prod,mul_assoc]

theorem link_val (hw : IsProductPositive W) (u v : V) {z : ℂ} (hz : ‖z‖=1) :
    qf W (along v + z • across u) =
    qf W (along v) + qf W (across u) + 2*(z*link W u v).re := by
  rw [← across_scale,middle_val hw,across_scale,qf_scale,hz,one_pow,one_mul,
    link,scale2]
  rfl

theorem link_bound (hw : IsProductPositive W) (ht : Top W) (hu : Side u)
    (hu' : vn u=1) (hv' : vn v=1) : ‖link W u v‖ ≤ peak W := by
  obtain ⟨z,hz,he⟩ := turn_link (link W u v)
  have hh := hessian hw ht (z • u) v
  have hs : Side (z • u) := by rw [Side,Pi.smul_apply,hu,smul_zero]
  rw [middle_norm hs,vn_smul,hz,hu',hv',across_scale,link_val hw _ _ hz,he] at hh
  have ha : 0 ≤ qf W (along v) := hw.2 _ _
  have hb : 0 ≤ qf W (across u) := hw.2 _ _
  linarith

theorem test_link (hw : IsProductPositive W) (u v : V) (y : ℝ) (hy : 0 ≤ y) :
    0 ≤ qf W (Pair.prod u v) +
      y*(qf W (along v)+qf W (across u)-2*‖link W u v‖) + y^2*peak W := by
  obtain ⟨z,hz,he⟩ := turn_link (link W u v)
  let a := (Real.sqrt y:ℂ)
  have ha : ‖a‖^2 = y := by
    rw [show a = (Real.sqrt y:ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      Real.sq_sqrt hy]
  have hh := test_four hw u v a (a*(-z))
  rw [mul_smul,← smul_add,qf_scale,ha,link_val hw _ _ (by rw [norm_neg,hz] : ‖-z‖=1),
    neg_mul,Complex.neg_re,he,norm_mul,norm_mul,norm_neg,hz,mul_one,← sq,ha] at hh
  linarith

end Triangle

end OpenQuantumProblem15

end

/- OQP15.TriangleLocalFloor -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr

theorem unit_floor (hw : IsProductPositive W) (ht : Top W) (hc : 0 < peak W)
    (hu : Side u) (hu' : vn u=1) (hv' : vn v=1) :
    ‖link W u v‖^2 ≤ peak W * (qf W (Pair.prod u v) + qf W (along v) + qf W (across u)) := by
  let c := peak W
  let t := ‖link W u v‖
  let y := t/c
  have hy : 0 ≤ y := div_nonneg (norm_nonneg _) hc.le
  have hy' : y ≤ 1 := (div_le_one hc).mpr (link_bound hw ht hu hu' hv')
  have hh := test_link hw u v y hy
  have ha : 0 ≤ qf W (along v) := hw.2 _ _
  have hb : 0 ≤ qf W (across u) := hw.2 _ _
  have he : y*c = t := div_mul_cancel₀ _ hc.ne'
  have hg := mul_le_mul_of_nonneg_right hy' (add_nonneg ha hb)
  change 0 ≤ _ + y*(_ + _ - 2*t) + y^2*c at hh
  change t^2 ≤ c * _
  have hk : 0 ≤ qf W (Pair.prod u v) + (qf W (along v)+qf W (across u)) - y*t := by
    linarith only [hh,hg,congrArg (fun z => y*z) he]
  have hc' : 0 ≤ c := hc.le
  linarith only [mul_nonneg hc' hk,congrArg (fun z => z*t) he]

theorem local_floor (hw : IsProductPositive W) (ht : Top W) (hc : 0 < peak W)
    (hu : Side u) (v : V) :
    ‖link W u v‖^2 ≤ peak W * (qf W (Pair.prod u v) + vn u^2*qf W (along v) +
      vn v^2*qf W (across u)) := by
  by_cases hu0 : u = 0
  · simp [hu0,link,L,Pair.prod,qf,across,vn,dotProduct,mulVec]
  by_cases hv0 : v = 0
  · simp [hv0,link,L,Pair.prod,qf,along,vn,dotProduct,mulVec]
  obtain ⟨a,ha,ha'⟩ := normalize_factor hu0
  obtain ⟨b,hb,hb'⟩ := normalize_factor hv0
  have hs : Side (a • u) := by rw [Side,Pi.smul_apply,hu,smul_zero]
  have he := vn_unit ha'
  have hf := vn_unit hb'
  have hh := unit_floor hw ht hc hs he hf
  have hp : Pair.prod (a • u) (b • v) = (a*b) • Pair.prod u v := by
    funext p
    simp only [Pair.prod,Pi.smul_apply,smul_eq_mul]
    ring
  have hv : along (b • v) = b • along v := by
    funext p
    simp only [along,Pair.prod,Pi.smul_apply,smul_eq_mul]
    ring
  rw [hp,hv,across_scale,qf_scale,qf_scale,qf_scale,link,scale1,scale2,norm_mul,norm_mul,
    norm_mul,norm_star,mul_pow,mul_pow,mul_pow] at hh
  rw [vn_smul] at he hf
  apply le_of_mul_le_mul_left _ (show 0 < ‖a‖^2 * ‖b‖^2 by positivity)
  have he' : ‖a‖^2*vn u^2=1 := by rw [← mul_pow,he,one_pow]
  have hf' : ‖b‖^2*vn v^2=1 := by rw [← mul_pow,hf,one_pow]
  unfold link
  linarith only [hh,congrArg (fun z => peak W*‖b‖^2*qf W (along v)*z) he',
    congrArg (fun z => peak W*‖a‖^2*qf W (across u)*z) hf']

end Triangle

end OpenQuantumProblem15

end

/- OQP15.TriangleRemainder -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr
noncomputable def linkVec (W : Big) : Vec9 := fun p => W (p.1,0) (0,p.2)
noncomputable def rema (W : Big) : Big :=
  (peak W:ℂ) • (W + (1:M) ⊗ₖ piece W 0 0 + piece (rev W) 0 0 ⊗ₖ (1:M)) -
    partialTranspose (proj (linkVec W))

theorem link_phi (hw : W.IsHermitian) (u v : V) :
    phi (linkVec W) u (star v) = link W u v := by
  simp only [phi,linkVec,link,L,Pair.prod,dotProduct,Fintype.sum_prod_type,Pi.star_apply,
    hw.apply,mulVec]
  simp [e,axis,Pi.single_apply,ite_mul,mul_ite,apply_ite (star : ℂ → ℂ),Finset.sum_ite_irrel,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem link_pt (hw : W.IsHermitian) (u v : V) :
    qf (partialTranspose (proj (linkVec W))) (Pair.prod u v) = ‖link W u v‖^2 := by
  rw [qf,pt_product]
  change (L (proj (linkVec W)) u (star v) u (star v)).re = _
  rw [proj_test,link_phi hw,norm2]
  simp only [Complex.star_def,Complex.mul_conj',← Complex.ofReal_pow,
    Complex.ofReal_re]

theorem along_piece (W : Big) (v : V) :
    qf W (along v) = (star v ⬝ᵥ piece W 0 0 *ᵥ v).re := by
  change (L W (e 0) v (e 0) v).re = _
  rw [← rev_L,← block_pair,← joint_axes W 0 0]
  rfl

theorem across_piece (W : Big) (u : V) :
    qf W (across u) = (star u ⬝ᵥ piece (rev W) 0 0 *ᵥ u).re := by
  rw [← along_piece]
  exact congrArg Complex.re (rev_L W u (e 0) u (e 0)).symm

theorem rema_val (hw : W.IsHermitian) (u v : V) :
    qf (rema W) (Pair.prod u v) =
    peak W * (qf W (Pair.prod u v) + vn u^2*qf W (along v) +
      vn v^2*qf W (across u)) - ‖link W u v‖^2 := by
  rw [← link_pt hw u v,along_piece,across_piece]
  simp only [qf,rema,sub_mulVec,smul_mulVec,add_mulVec,moved,one_mulVec,dotProduct_sub,
    dotProduct_smul,smul_eq_mul,dotProduct_add,prod_dot,Complex.sub_re,
    Complex.re_ofReal_mul,Complex.add_re,star_dot_self_eq]
  rw [mul_comm _ ((vn v ^ 2:ℝ):ℂ),Complex.re_ofReal_mul]

theorem rema_herm (hw : IsProductPositive W) : (rema W).IsHermitian := by
  unfold rema
  apply IsHermitian.sub _ (pt_hermitian (proj_hermitian _))
  apply IsHermitian.smul _ (show IsSelfAdjoint (peak W:ℂ) by simp [IsSelfAdjoint])
  rw [IsHermitian,conjTranspose_add,conjTranspose_add,conjTranspose_kronecker,
    conjTranspose_kronecker,conjTranspose_one,hw.1.eq,piece_star hw.1,piece_star (rev_bp hw).1]

theorem rema_bp (hw : IsProductPositive W) (ht : Top W) (hc : 0 < peak W) :
    IsProductPositive (coreW (rema W)) := by
  constructor
  · have hh := rema_herm hw
    ext i j : 2
    rw [conjTranspose_apply,coreW,masked,masked,star_mul,star_mul,star_star,hh.apply]
    ring
  intro u v
  change 0 ≤ (L (masked (rema W) cutV cutV) u v u v).re
  rw [mask_L]
  have hs : Side (cutV*u) := by simp [Side,cutV]
  change 0 ≤ qf (rema W) (Pair.prod (cutV*u) (cutV*v))
  rw [rema_val hw.1]
  exact sub_nonneg.mpr (local_floor hw ht hc hs _)

end Triangle

end OpenQuantumProblem15

end

/- OQP15.TriangleRemainderTrace -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr

theorem core_sum (W : Big) :
    (coreW W).trace.re = ∑ i : Fin 2, ∑ j : Fin 2, (W (i.succ,j.succ) (i.succ,j.succ)).re := by
  simp [coreW,masked,cutV,Matrix.trace,Pair.prod,Fintype.sum_prod_type,Fin.sum_univ_succ]

theorem tau_entries (hw : IsProductPositive W) (ht : Top W) :
    tau W^2 = ∑ i : Fin 2, ∑ j : Fin 2, ‖W (i.succ,0) (0,j.succ)‖^2 := by
  have he (i j : I) : ‖W (0,j) (i,0)‖ = ‖W (i,0) (0,j)‖ := by rw [← hw.1.apply,norm_star]
  have hz (i : I) (hi : i ≠ 0) : W (i,0) (0,0) = 0 := (first_order hw.1 ht).2 i hi
  simp only [tau_sq,leg,vn_total,col0,piece,Fin.sum_univ_two,Fin.sum_univ_three,he]
  norm_num [hz 1 (by decide),hz 2 (by decide)]

theorem remainder_trace (hw : IsProductPositive W) (ht : Top W) (hr : W.trace = 1) :
    (coreW (rema W)).trace.re = peak W*(1-peak W+width W)-tau W^2 := by
  have hd (i j : I) : (rema W (i,j) (i,j)).re =
      peak W*((W (i,j) (i,j)).re+(W (0,j) (0,j)).re+(W (i,0) (i,0)).re) -
      ‖W (i,0) (0,j)‖^2 := by
    simp [rema,partialTranspose,proj,linkVec,vecMulVec,piece,rev,
      Complex.mul_conj',-Complex.ofReal_pow]
    rw [← Complex.ofReal_pow,Complex.ofReal_re]
    ring
  have he := core_trace W hr
  rw [core_sum] at he
  rw [core_sum,tau_entries hw ht]
  simp only [hd,Fin.sum_univ_two,width,flank_eq,rev,Prod.swap,show (0:Fin 2).succ = (1:I) from rfl,
    show (1:Fin 2).succ = (2:I) from rfl] at he ⊢
  linear_combination peak W * he

end Triangle

end OpenQuantumProblem15

end

/- OQP15.TriangleCeiling -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

noncomputable def capH (W : Big) := 1 + width W - tau W^2 / peak W
noncomputable def capK (W : Big) := eps W^2 / (2*peak W^2)

theorem capH_diag (hw : IsProductPositive W) (ht : Top W) (hr : W.trace = 1)
    (hc : 0 < peak W) :
    peak W * (capH W - peak W) = (coreW (rema W)).trace.re := by
  rw [remainder_trace hw ht hr,capH]
  field_simp
  ring

theorem small_schur (hw : IsProductPositive W) (ht : Top W) (hr : W.trace = 1)
    (hd : eps W ≤ 332/10000) (hs : Shape W) (hc : peak W < 421/1000) :
    capH W < 5334/10000 ∧ xi W^2 + capK W < (5334/10000-peak W)*(5334/10000-capH W) := by
  have hp : 0 < peak W := lt_trans (by norm_num) hs.lower
  have he : 0 ≤ eps W := (mul_nonneg hp.le (width_pos hw)).trans (gap_le hw ht hr)
  have he' := pow_le_pow_left₀ he hd 2
  have hk : 0 ≤ capK W := by unfold capK; positivity
  apply schur_rates hs.lower.le hc.le (width_pos hw) hs.small.le (G2_pos W) hk
    (pow_le_pow_left₀ (xi_pos W) hs.tiny.le 2)
  · exact (G2_bound hw ht hr).trans (mul_le_mul_of_nonneg_left he' (by norm_num))
  · have hh : peak W^2 * capK W = eps W^2/2 := by unfold capK; field_simp
    linarith only [hh,he']
  rw [capH_diag hw ht hr hp,remainder_trace hw ht hr]
  linarith only [combined_cost hw ht hr,hd]

theorem large_leak (hw : IsProductPositive W) (ht : Top W) (hr : W.trace = 1)
    (hc : 529/1000 < peak W) :
    G2 W ≤ 3*capK W/2 ∧ width W*(1-width W) ≤ eps W + 3*capK W/2 := by
  have hp : 0 < peak W := lt_trans (by norm_num) hc
  have hh : peak W^2 * capK W = eps W^2/2 := by unfold capK; field_simp
  have he : G2 W ≤ 3*capK W/2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
    linarith only [G2_bound hw ht hr,hh]
  exact ⟨he,(width_bound hw ht hr).trans (add_le_add le_rfl he)⟩

end Triangle

end OpenQuantumProblem15

end
