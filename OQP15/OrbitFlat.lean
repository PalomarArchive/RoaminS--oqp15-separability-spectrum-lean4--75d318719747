module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.OrbitFrame

@[expose] public section

/- OQP15.OrbitExchange -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitVariation
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress
variable {n m : ℕ} {R F G U : State n m} {x y u w v : Vec n m} {a b d : ℝ}

theorem swap_operator (hg : G.IsHermitian) (hx : Eigen G a x) (hy : Eigen G b y)
    (h : Frame x y) :
    swapU x y * G * star (swapU x y) =
      G + ((a-b:ℝ):ℂ) • (proj y-proj x) := by
  let T := G - (a:ℂ) • proj x - (b:ℂ) • proj y
  have ht : T.IsHermitian := by
    unfold T
    rw [IsHermitian,conjTranspose_sub,conjTranspose_sub,conjTranspose_smul,conjTranspose_smul,
      (proj_hermitian x).eq,(proj_hermitian y).eq,hg.eq]
    simp
  have he : T *ᵥ (x-y) = 0 := by
    unfold T
    unfold Eigen at hx hy
    rw [mulVec_sub]
    simp only [sub_mulVec,smul_mulVec,proj,dyad_vec,hx,hy,h.le,h.ri,h.lr,h.rl,
      one_smul,zero_smul,smul_zero,sub_zero,sub_self]
  have hl : T * swapU x y = T := by
    rw [swapU,Matrix.mul_sub,mul_one,proj,mul_vecMulVec,he]
    simp
  have hs : star (swapU x y) = swapU x y := by
    change (swapU x y)ᴴ = _
    rw [swapU,conjTranspose_sub,conjTranspose_one,(proj_hermitian _).eq]
  have hr := congrArg star hl
  have ht' : star T = T := ht.eq
  rw [star_mul,ht',hs] at hr
  have hc : swapU x y * T * star (swapU x y) = T := by rw [hr,hs,hl]
  unfold T at hc
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,proj_conj,
    (swap_move h).1,(swap_move h).2] at hc
  rw [Complex.ofReal_sub]
  linear_combination (norm := module) hc

theorem swap_trace (hg : G.IsHermitian) (hx : Eigen G a x) (hy : Eigen G b y)
    (h : Frame x y) (R : State n m) :
    (G * (swapU x y * R * star (swapU x y))).trace.re =
      (G*R).trace.re + (a-b)*((form R y).re - (form R x).re) := by
  have hs : star (swapU x y) = swapU x y := by
    change (swapU x y)ᴴ = _
    rw [swapU,conjTranspose_sub,conjTranspose_one,(proj_hermitian _).eq]
  have he : (G * (swapU x y * R * star (swapU x y))).trace =
      (swapU x y * G * star (swapU x y) * R).trace := by
    rw [hs,← Matrix.mul_assoc G,trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  have hh (u) : (proj u * R).trace = form R u := by
    rw [trace_mul_comm,proj,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
    rfl
  rw [he,swap_operator hg hx hy h,Matrix.add_mul,Matrix.smul_mul,Matrix.sub_mul,
    trace_add,trace_smul,trace_sub,hh,hh,smul_eq_mul,Complex.add_re,Complex.re_ofReal_mul,
    Complex.sub_re]

theorem reverse_order (ha : IsAbsolutelyPPT R) (hv : partialTranspose R *ᵥ v = 0)
    (hx : Eigen (partialTranspose (proj v)) a x)
    (hy : Eigen (partialTranspose (proj v)) b y) (h : Frame x y) (hab : b < a) :
    (form R x).re ≤ (form R y).re := by
  have ht := ha _ (swap_unit h)
  have he := swap_trace (pt_hermitian (proj_hermitian v)) hx hy h R
  have hz : form (partialTranspose R) v = 0 := by rw [form,hv,dotProduct_zero]
  rw [kernel_trace,kernel_trace,hz,Complex.zero_re,zero_add] at he
  have hh := (Complex.nonneg_iff.mp (ht.dotProduct_mulVec_nonneg v)).1
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hab)
  rw [← he]
  exact hh

end OrbitVariation

end OpenQuantumProblem15

end

/- OQP15.OrbitGradient -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitVariation
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress
variable {n m : ℕ} {R F G U : State n m} {x y u w v : Vec n m} {a b d : ℝ}

noncomputable def gradient (v z : Vec n m) :=
  partialTranspose (proj (v+z)) - partialTranspose (proj (v-z))

theorem gradient_herm (v z : Vec n m) : (gradient v z).IsHermitian :=
  (pt_hermitian (proj_hermitian _)).sub (pt_hermitian (proj_hermitian _))

theorem gradient_zero (hr : IsDensityMatrix R) (hv : partialTranspose R *ᵥ v = 0)
    (z : Vec n m) : (gradient v z * R).trace.re = 0 := by
  have he : star v ⬝ᵥ partialTranspose R *ᵥ z = 0 := by
    rw [Kondra.move_dot (pt_hermitian hr.1.isHermitian),hv,star_zero,zero_dotProduct]
  rw [gradient,Matrix.sub_mul,trace_sub,kernel_trace,kernel_trace,form,form,mulVec_add,
    mulVec_sub,hv,zero_add,zero_sub,star_add,star_sub,add_dotProduct,sub_dotProduct,
    dotProduct_neg,dotProduct_neg,he]
  simp

theorem same_weight (hr : IsDensityMatrix R) (ha : IsAbsolutelyPPT R)
    (hv : partialTranspose R *ᵥ v = 0) {z : Vec n m}
    (hx : Eigen (partialTranspose (proj v)) d x)
    (hy : Eigen (partialTranspose (proj v)) d y)
    (gx : Eigen (gradient v z) a x) (gy : Eigen (gradient v z) b y)
    (h : Frame x y) (hne : a ≠ b) : (form R x).re = (form R y).re := by
  have hu := swap_unit h
  have hh := invariant_kernel ha hv hu (swap_comm (pt_hermitian (proj_hermitian v)) hx hy)
  have he := swap_trace (gradient_herm v z) gx gy h R
  rw [gradient_zero (Bridge.isDensityMatrix_conj hr hu) hh,gradient_zero hr hv,zero_add] at he
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left (sub_ne_zero.mpr hne))).symm

def Flat (R F : State n m) (d : ℝ) :=
  ∀ x y, Eigen F d x → Eigen F d y → Frame x y → (form R x).re = (form R y).re

theorem flat_of_gradient (hr : IsDensityMatrix R) (ha : IsAbsolutelyPPT R)
    (hv : partialTranspose R *ᵥ v = 0) {z : Vec n m}
    (hx : Eigen (partialTranspose (proj v)) d x)
    (hy : Eigen (partialTranspose (proj v)) d y)
    (gx : Eigen (gradient v z) a x) (gy : Eigen (gradient v z) b y)
    (h : Frame x y) (hne : a ≠ b) : Flat R (partialTranspose (proj v)) d := by
  intro u w hu hw huv
  obtain ⟨U,hU,hc,hl,hr'⟩ :=
    transport (pt_hermitian (proj_hermitian v)) hu hw hx hy huv h
  have hz := invariant_kernel ha hv hU hc
  have he := same_weight (Bridge.isDensityMatrix_conj hr hU) (rotation ha hU) hz hx hy gx gy h hne
  have hm (p : Vec n m) :
      form (U * R * star U) (U *ᵥ p) = form R p := by
    have hh : star U *ᵥ (U *ᵥ p) = p := by
      rw [mulVec_mulVec,mem_unitaryGroup_iff'.mp hU,one_mulVec]
    rw [form,← mulVec_mulVec,hh,← mulVec_mulVec,move_inner hU]
    rfl
  rw [← hl,← hr',hm,hm] at he
  exact he

end OrbitVariation

end OpenQuantumProblem15

end

/- OQP15.OrbitFlat -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitVariation
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress
variable {n m : ℕ} {R F G U : State n m} {x y u w v : Vec n m} {a b d : ℝ}

theorem Eigen.add (hx : Eigen F a x) (hy : Eigen F a y) : Eigen F a (x+y) := by
  rw [Eigen,mulVec_add,hx,hy,smul_add]

theorem plus_minus (h : Frame x y) :
    Frame ((SpectrumTest.q:ℂ) • (x+y)) ((SpectrumTest.q:ℂ) • (x-y)) := by
  have he : (SpectrumTest.q:ℂ)^2 = 1/2 := by rw [← Complex.ofReal_pow,SpectrumTest.qsq]; norm_num
  constructor <;>
    simp only [star_smul,star_add,star_sub,smul_dotProduct,dotProduct_smul,
      add_dotProduct,sub_dotProduct,dotProduct_add,dotProduct_sub,h.le,h.ri,h.lr,h.rl,
      smul_eq_mul,Complex.star_def,Complex.conj_ofReal] <;> norm_num <;>
    linear_combination 2 * he

theorem form_scale (R : State n m) (x : Vec n m) (s : ℝ) :
    (form R ((s:ℂ) • x)).re = s^2*(form R x).re := by
  rw [form,star_smul,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,← mul_assoc,Complex.star_def,Complex.conj_ofReal,← sq,
    ← Complex.ofReal_pow,Complex.re_ofReal_mul]
  rfl

theorem adjoint_pair (hr : R.IsHermitian) (x y) :
    pairing R x y = star (pairing R y x) := by
  rw [pairing,Kondra.move_dot hr,pairing]
  simp only [dotProduct,star_sum,star_mul,Pi.star_apply,star_star]

theorem Flat.cross (h : Flat R F d) (hr : R.IsHermitian)
    (hx : Eigen F d x) (hy : Eigen F d y) (hf : Frame x y) :
    (pairing R y x).re = 0 := by
  have he := h _ _ ((hx.add hy).smul (SpectrumTest.q:ℂ))
    ((hx.sub hy).smul (SpectrumTest.q:ℂ)) (plus_minus hf)
  rw [form_scale,form_scale,SpectrumTest.qsq] at he
  have hh := congrArg Complex.re (adjoint_pair hr x y)
  rw [Complex.star_def,Complex.conj_re] at hh
  simp only [form,star_add,star_sub,mulVec_add,mulVec_sub,add_dotProduct,sub_dotProduct,
    dotProduct_add,dotProduct_sub,Complex.add_re,Complex.sub_re] at he
  unfold pairing at hh ⊢
  linarith

theorem Flat.eigen (h : Flat R F d) (hr : R.IsHermitian) (hc : F*R=R*F)
    (hx : Eigen F d x) (hu : star x ⬝ᵥ x = 1) : Eigen R (form R x).re x := by
  let z := R *ᵥ x - ((form R x).re:ℂ) • x
  have hz : Eigen F d z := by
    refine Eigen.sub ?_ (hx.smul _)
    rw [Eigen,mulVec_mulVec,hc,← mulVec_mulVec,hx,Matrix.mulVec_smul]
  have hs : star x ⬝ᵥ z = 0 := by
    unfold z
    rw [dotProduct_sub,dotProduct_smul,hu,smul_eq_mul,mul_one,← (form_real hr x).2]
    exact sub_self _
  suffices z = 0 from sub_eq_zero.mp this
  by_contra hn
  obtain ⟨s,hv⟩ := normalize hn
  have ht : star x ⬝ᵥ ((s:ℂ) • z) = 0 := by rw [dotProduct_smul,hs,smul_zero]
  have ht' : star ((s:ℂ) • z) ⬝ᵥ x = 0 := by rw [Kondra.dot_flip,ht,star_zero]
  have hf : Frame x ((s:ℂ) • z) := ⟨hu,by simpa only [Complex.coe_smul] using hv,ht,ht'⟩
  have h0 := h.cross hr hx (hz.smul (s:ℂ)) hf
  have he : star ((s:ℂ) • z) ⬝ᵥ z = pairing R ((s:ℂ) • z) x := by
    conv_lhs => rhs; unfold z
    rw [dotProduct_sub,dotProduct_smul,ht',smul_zero,sub_zero]
    rfl
  have h1 := congrArg Complex.re hf.ri
  rw [dotProduct_smul,he,smul_eq_mul,Complex.re_ofReal_mul,h0,mul_zero,Complex.one_re] at h1
  exact zero_ne_one h1

end OrbitVariation

end OpenQuantumProblem15

end
