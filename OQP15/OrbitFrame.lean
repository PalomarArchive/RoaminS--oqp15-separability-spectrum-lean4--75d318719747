module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.BoundaryTests
public import OQP15.Edges

@[expose] public section

/- OQP15.BoundaryBall -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace PurityContact
open _root_.OpenQuantumProblem15.Maximal Compress
variable {n m : ℕ} {R H : State n m} {v : Vec n m}

theorem from_generated (hs : Pair.Generated R) : GurvitsBarnum.IsSeparable R := by
  obtain ⟨r,p,a,b,hp,ha,hb,rfl⟩ := hs
  refine GurvitsBarnum.isSeparable_sum' _ (fun i _ =>
    GurvitsBarnum.IsSeparable.smul_nonneg ?_ (hp i))
  have hg (A : Kondra.Sq n) (B : Kondra.Sq m) (hA : A.PosSemidef) (hB : B.PosSemidef) :
      GurvitsBarnum.IsSeparable (A ⊗ₖ B) := by
    obtain ⟨s,x,rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hA
    obtain ⟨t,y,rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hB
    have he : (∑ i, vecMulVec (x i) (star (x i))) ⊗ₖ
        (∑ j, vecMulVec (y j) (star (y j))) =
        ∑ i, ∑ j, GurvitsBarnum.prodRankOne (x i) (y j) := by
      ext k l : 2
      simp only [Matrix.sum_apply,GurvitsBarnum.prodRankOne,kroneckerMap_apply,
        Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [he]
    exact GurvitsBarnum.isSeparable_sum' _ fun _ _ => GurvitsBarnum.isSeparable_sum' _
      fun _ _ => GurvitsBarnum.isSeparable_prodRankOne _ _
  exact hg _ _ (ha i).1 (hb i).1

theorem free_generated (hs : GurvitsBarnum.IsSeparable R) (he : R *ᵥ v = 0)
    (hb : ∀ x y, phi v x y = 0 → 0 ≤ (form H (Pair.prod x y)).re) :
    0 ≤ (H*R).trace.re := by
  obtain ⟨r,a,b,rfl⟩ := hs
  have hn (i) := (Complex.nonneg_iff.mp
    ((GurvitsBarnum.posSemidef_prodRankOne (a i) (b i)).dotProduct_mulVec_nonneg v)).1
  have ht := congrArg (fun z => (star v ⬝ᵥ z).re) he
  simp only [Matrix.sum_mulVec,dotProduct_sum,Complex.re_sum,dotProduct_zero,Complex.zero_re] at ht
  rw [Matrix.mul_sum,trace_sum,Complex.re_sum]
  apply Finset.sum_nonneg
  intro i hi
  have hz := (Finset.single_le_sum (fun j _ => hn j) hi).trans ht.le
  let x := Pair.prod (a i) (b i)
  change 0 ≤ (H * GurvitsBarnum.prodRankOne (a i) (b i)).trace.re
  rw [GurvitsBarnum.trace_mul_prodRankOne]
  apply hb (a i) (b i)
  rw [GurvitsBarnum.prodRankOne_eq,dyad_vec,dotProduct_smul,smul_eq_mul] at hz
  change ((star x ⬝ᵥ v) * (star v ⬝ᵥ x)).re ≤ 0 at hz
  rw [Kondra.dot_flip x v,Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,
    Complex.ofReal_re] at hz
  exact norm_eq_zero.mp (show ‖star v ⬝ᵥ x‖ = 0 by nlinarith)

theorem Boundary.excludes_ball (h : Boundary R v) (hn : 2 ≤ n) (hm : 2 ≤ m)
    {t : ℝ} (ht : 0 < t)
    (hs : GurvitsBarnum.IsSeparable (partialTranspose R - t • (1-proj v))) : False := by
  obtain ⟨H,_,hk,hp,hg,hb⟩ := h.restricted hn hm
  have hv := h.2.2.2.2.1
  have hz := h.2.2.2.2.2.2.1
  have he : (partialTranspose R - t • (1-proj v)) *ᵥ v = 0 := by
    rw [sub_mulVec,hz,smul_mulVec,sub_mulVec,one_mulVec,proj,dyad_vec,hv,
      one_smul,sub_self,smul_zero,sub_zero]
  have hq : H * proj v = 0 := by rw [proj,mul_vecMulVec,hk]; simp
  have hh := free_generated hs he hb
  rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_sub,mul_one,hq,sub_zero,trace_sub,
    trace_smul,Complex.sub_re,Complex.real_smul,Complex.re_ofReal_mul] at hh
  linarith only [hh,hg,mul_pos ht hp]

end PurityContact

end OpenQuantumProblem15

end

/- OQP15.OrbitTransport -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitVariation
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress
variable {n m : ℕ} {R F G U : State n m} {x y u w v : Vec n m} {a b d : ℝ}

def Eigen (F : State n m) (a : ℝ) (x : Vec n m) := F *ᵥ x = (a:ℂ) • x

theorem Eigen.sub (hx : Eigen F a x) (hy : Eigen F a y) : Eigen F a (x-y) := by
  rw [Eigen,mulVec_sub,hx,hy,smul_sub]

theorem Eigen.smul (hx : Eigen F a x) (z : ℂ) : Eigen F a (z • x) := by
  rw [Eigen,Matrix.mulVec_smul,hx,smul_comm]

theorem Eigen.dyad (hx : Eigen F a x) (hf : F.IsHermitian) :
    F * proj x = (a:ℂ) • proj x ∧ proj x * F = (a:ℂ) • proj x := by
  have he : F * proj x = (a:ℂ) • proj x := by
    rw [proj,mul_vecMulVec,hx]
    ext i j : 2
    simp only [vecMulVec_apply,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc]
  refine ⟨he,?_⟩
  have hh := congrArg conjTranspose he
  rw [conjTranspose_mul,hf.eq,(proj_hermitian x).eq,conjTranspose_smul,(proj_hermitian x).eq,
    Complex.star_def,Complex.conj_ofReal] at hh
  exact hh

theorem transvection (hf : F.IsHermitian) (hx : Eigen F a x) (hy : Eigen F a y)
    (hu : star x ⬝ᵥ x = 1) (hv : star y ⬝ᵥ y = 1) :
    ∃ U ∈ unitaryGroup _ ℂ, U*F=F*U ∧ U *ᵥ x = y ∧
      ∀ z, star x ⬝ᵥ z = 0 → star y ⬝ᵥ z = 0 → U *ᵥ z = z := by
  by_cases he : x=y
  · exact ⟨1,Submonoid.one_mem _,by simp,by simpa,by simp⟩
  let r := star x ⬝ᵥ y
  let q := x-y
  let c := (1-star r)⁻¹
  have he' : star y ⬝ᵥ x = star r := Kondra.dot_flip y x
  have hn : star q ⬝ᵥ q = 2-r-star r := by
    unfold q r
    rw [star_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,hu,hv,he']
    unfold r
    ring
  have h0 : 1-r ≠ 0 := by
    intro hz
    have hh := mass q
    rw [hn,← sub_eq_zero.mp hz,star_one] at hh
    have hpos := Bridge.sum_norm_sq_pos (show q ≠ 0 from sub_ne_zero.mpr he)
    have hzero : (∑ i, ‖q i‖ ^ 2 : ℝ) = 0 := by
      apply Complex.ofReal_eq_zero.mp
      rw [← hh]
      norm_num
    exact hpos.ne' hzero
  have h1 : 1-star r ≠ 0 := by simpa using star_ne_zero.mpr h0
  have hq : proj q * proj q = (2-r-star r) • proj q := by
    change dy q q * dy q q = _ • dy q q
    rw [dy_mul,hn]
  have hs : star (proj q) = proj q := (proj_hermitian _).eq
  refine ⟨1-c • proj q,?_,?_,?_,?_⟩
  · have hcc : c * star c * (2-r-star r) = c + star c := by
      simp only [c,star_inv₀,star_sub,star_one,star_star]
      field_simp
      ring
    rw [mem_unitaryGroup_iff,star_sub,star_one,star_smul,hs,
      sub_mul,one_mul,mul_sub,mul_one,Matrix.smul_mul,Matrix.mul_smul,hq,
      smul_smul,smul_smul,hcc,add_smul]
    abel
  · obtain ⟨hl,hr⟩ := (hx.sub hy).dyad hf
    rw [Matrix.sub_mul,Matrix.mul_sub,one_mul,mul_one,Matrix.smul_mul,Matrix.mul_smul,hl,hr]
  · have hh : star q ⬝ᵥ x = 1-star r := by unfold q; rw [star_sub,sub_dotProduct,hu,he']
    rw [sub_mulVec,one_mulVec,smul_mulVec,proj,dyad_vec,hh,smul_smul,
      show c*(1-star r) = 1 from inv_mul_cancel₀ h1,one_smul]
    exact sub_sub_cancel x y
  · intro z hz hz'
    unfold q
    rw [sub_mulVec,one_mulVec,smul_mulVec,proj,dyad_vec,star_sub,sub_dotProduct,hz,hz',
      sub_zero,zero_smul,smul_zero,sub_zero]

end OrbitVariation

end OpenQuantumProblem15

end

/- OQP15.OrbitFrame -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitVariation
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress
variable {n m : ℕ} {R F G U : State n m} {x y u w v : Vec n m} {a b d : ℝ}

theorem move_inner (hU : U ∈ unitaryGroup _ ℂ) (x y) :
    star (U *ᵥ x) ⬝ᵥ U *ᵥ y = star x ⬝ᵥ y := by
  rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec,
    show Uᴴ*U = 1 from mem_unitaryGroup_iff'.mp hU,one_mulVec]

theorem transport (hf : F.IsHermitian) (hx : Eigen F a x) (hy : Eigen F a y)
    (hu : Eigen F a u) (hw : Eigen F a w) (hxy : Frame x y) (huw : Frame u w) :
    ∃ U ∈ unitaryGroup _ ℂ, U*F=F*U ∧ U *ᵥ x = u ∧ U *ᵥ y = w := by
  obtain ⟨B,hb,hc,he,_⟩ := transvection hf hx hu hxy.le huw.le
  have hh : Eigen F a (B *ᵥ y) := by
    rw [Eigen,mulVec_mulVec,← hc,← mulVec_mulVec,hy,Matrix.mulVec_smul]
  obtain ⟨C,hC,hc',hf',hl⟩ := transvection hf hh hw ((move_inner hb y y).trans hxy.ri) huw.ri
  refine ⟨C*B,Submonoid.mul_mem _ hC hb,?_,?_,?_⟩
  · rw [Matrix.mul_assoc,hc,← Matrix.mul_assoc,hc',Matrix.mul_assoc]
  · rw [← mulVec_mulVec,he,hl _ _ huw.rl]
    rw [← he,move_inner hb,hxy.rl]
  · rw [← mulVec_mulVec,hf']

noncomputable def swapU (x y : Vec n m) := 1-proj (x-y)

theorem swap_unit (h : Frame x y) : swapU x y ∈ unitaryGroup _ ℂ := by
  have he : star (x-y) ⬝ᵥ (x-y) = 2 := by
    rw [star_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,h.le,h.ri,h.lr,h.rl]
    norm_num
  have hh : proj (x-y) * proj (x-y) = (2:ℂ) • proj (x-y) := by
    change dy _ _ * dy _ _ = _
    rw [dy_mul,he]
    rfl
  have hs : star (proj (x-y)) = proj (x-y) := (proj_hermitian _).eq
  rw [mem_unitaryGroup_iff,swapU,star_sub,star_one,hs,Matrix.sub_mul,one_mul,
    Matrix.mul_sub,mul_one,hh,two_smul]
  abel

theorem swap_move (h : Frame x y) :
    swapU x y *ᵥ x = y ∧ swapU x y *ᵥ y = x := by
  constructor
  · rw [swapU,sub_mulVec,one_mulVec,proj,dyad_vec,star_sub,sub_dotProduct,h.le,h.rl,
      sub_zero,one_smul,sub_sub_cancel]
  · rw [swapU,sub_mulVec,one_mulVec,proj,dyad_vec,star_sub,sub_dotProduct,h.lr,h.ri,
      zero_sub,neg_smul,one_smul]
    abel

theorem swap_comm (hf : F.IsHermitian) (hx : Eigen F a x) (hy : Eigen F a y) :
    swapU x y * F = F * swapU x y := by
  obtain ⟨hl,hr⟩ := (hx.sub hy).dyad hf
  rw [swapU,Matrix.sub_mul,Matrix.mul_sub,one_mul,mul_one,hr,hl]

end OrbitVariation

end OpenQuantumProblem15

end
