module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.ContactCommutation
public import OQP15.KondraSupport

@[expose] public section

/- OQP15.KondraExtremum -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Kondra
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation GurvitsBarnum.Contr
variable {n m : ℕ}

theorem left_bdd {A U : State n m} (ha : Bdd 1 A) (hu : U ∈ unitaryGroup _ ℂ) :
    Bdd 1 (U * A) := by
  intro u w
  have he : vn (Uᴴ *ᵥ u) = vn u := by
    apply (sq_eq_sq₀ (vn_nonneg _) (vn_nonneg _)).mp
    rw [vn_mulVec_sq,conjTranspose_conjTranspose,show U*Uᴴ = 1 from mem_unitaryGroup_iff.mp hu,one_mulVec,vn_sq]
  have hh := ha (Uᴴ *ᵥ u) w
  rw [star_mulVec,conjTranspose_conjTranspose,← dotProduct_mulVec,mulVec_mulVec,he] at hh
  exact hh

theorem extreme_real {z : ℂ} {c : ℝ} (hc : 0 < c)
    (h : ∀ t : ℝ, (twist c t*z).re ≤ 0) : star z = z := by
  have hi : z.im = 0 := by
    apply slope (u:=c*z.re)
    intro t
    have hh := h t
    simp only [twist,Complex.mul_re] at hh
    have hp : 0 < c^2+t^2 := by positivity
    field_simp at hh
    linarith
  apply Complex.ext
  · rfl
  · simp [hi]

theorem extreme_hermitian (G : State n m)
    (h : ∀ U ∈ unitaryGroup _ ℂ, (U*G).trace.re ≤ G.trace.re) :
    G.IsHermitian := by
  have hm (x : Vec n m) : star (pairing G x x) = pairing G x x := by
    by_cases hx : x = 0
    · simp [hx,pairing]
    have hc := Bridge.sum_norm_sq_pos hx
    apply extreme_real hc
    intro t
    have hq : dy x x * dy x x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) • dy x x := by
      rw [dy_mul,mass]
    have hh := h _ (twist_unitary hc (dy_adj x x) hq t)
    rw [Matrix.add_mul,one_mul,Matrix.smul_mul,trace_add,trace_smul,smul_eq_mul,
      trace_mul_comm (dy x x),dy,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,
      Complex.add_re] at hh
    unfold pairing
    linarith
  rw [IsHermitian,← sub_eq_zero]
  apply polar_zero
  intro x
  have hh : star (pairing G x x) = pairing Gᴴ x x := by
    rw [pairing,pairing,dotProduct_mulVec (star x) Gᴴ,← star_mulVec]
    simp only [dotProduct,star_sum,star_mul,Pi.star_apply,star_star]
  rw [hm] at hh
  rw [pairing,sub_mulVec,dotProduct_sub]
  exact sub_eq_zero.mpr hh.symm

end Kondra

end OpenQuantumProblem15

end

/- OQP15.KondraOrthogonal -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Kondra
open PurityContact GurvitsBarnum GurvitsBarnum.Contr
variable {n m : ℕ}

noncomputable def corner (W : State n m) (i j : Fin n) : State n m :=
  fun p q => if p.1=i ∧ q.1=j then W p q else 0

theorem corner_apply (A W : State n m) (i j k l : Fin n) (a b : Fin m) :
    (A*corner W i j) (k,a) (l,b) =
      if l=j then (matBlock A k i * matBlock W i j) a b else 0 := by
  by_cases h : l=j
  · subst l
    simp [corner,Matrix.mul_apply,Fintype.sum_prod_type,mul_ite]
    rw [Finset.sum_comm]
    simp
  simp [corner,Matrix.mul_apply,h]

theorem corner_trace (A W : State n m) (i j : Fin n) :
    (A*corner W i j).trace = choiMap W (matBlock A j i) j i := by
  simp only [Matrix.trace,Matrix.diag,Fintype.sum_prod_type,corner_apply,
    Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  change (matBlock A j i * matBlock W i j).trace = _
  rw [trace_mul_comm]
  rfl

theorem block_adj {W : State n m} (hw : W.IsHermitian) (i j : Fin n) :
    (matBlock W i j)ᴴ = matBlock W j i := by
  ext a b : 2
  exact hw.apply (j,a) (i,b)

structure Tight (W A : State n m) : Prop where
  hm : 0 < m
  bp : IsProductPositive W
  herm : A.IsHermitian
  bdd : Bdd 1 A
  eq : ∀ i j, deficit W A i j = 0

namespace Tight
variable {W A : State n m}

theorem maximal (h : Tight W A) (i j : Fin n) {X : Sq m} (hx : Bdd 1 X) :
    (matBlock W i j * X).trace.re ≤ (matBlock W i j * matBlock A j i).trace.re := by
  change (choiMap W X j i).re ≤ (choiMap W (matBlock A j i) j i).re
  have he := h.eq j i
  unfold deficit at he
  linarith only [he,choi_bound h.hm h.bp hx j i]

theorem fixes (h : Tight W A) (i : Fin n) :
    matBlock A i i * matBlock W i i = matBlock W i i := by
  have hg : (1-matBlock A i i).PosSemidef :=
    contraction_pos (block_adj h.herm i i) (bdd_block h.bdd i i)
  have he := h.eq i i
  change (matBlock W i i*1).trace.re + (matBlock W i i*1).trace.re -
    2*(matBlock W i i * matBlock A i i).trace.re = 0 at he
  rw [mul_one] at he
  have hh : ((1-matBlock A i i)*matBlock W i i).trace.re ≤ 0 := by
    rw [Matrix.sub_mul,one_mul,trace_sub,trace_mul_comm (matBlock A i i),Complex.sub_re]
    linarith
  have hz := kill_positive hg (Compress.piece_pos h.bp i) hh
  rw [Matrix.sub_mul,one_mul,sub_eq_zero] at hz
  exact hz.symm

theorem corner_herm (h : Tight W A) (i j : Fin n) :
    (A*corner W i j).IsHermitian := by
  apply extreme_hermitian
  intro U hu
  rw [← Matrix.mul_assoc,corner_trace,corner_trace]
  exact h.maximal i j (bdd_block (left_bdd h.bdd hu) j i)

theorem disjoint (h : Tight W A) {i j : Fin n} (hne : i ≠ j) :
    matBlock W i i * matBlock W i j = 0 := by
  have he : matBlock A i i * matBlock W i j = 0 := by
    ext a b : 2
    have hh := (h.corner_herm i j).apply (i,a) (j,b)
    simpa [corner_apply,hne] using hh.symm
  have hh := congrArg conjTranspose (h.fixes i)
  rw [conjTranspose_mul,block_adj h.herm,block_adj h.bp.1] at hh
  rw [← hh,Matrix.mul_assoc,he,mul_zero]

end Tight
end Kondra

end OpenQuantumProblem15

end

/- OQP15.KondraKernel -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Kondra
open PurityContact GurvitsBarnum GurvitsBarnum.Contr
variable {n m : ℕ}

theorem choi_vec (W : State n m) (x : Fin m → ℂ) (i j : Fin n) :
    choiMap W (vecMulVec x (star x)) j i = star x ⬝ᵥ matBlock W i j *ᵥ x := by
  change (matBlock W i j * vecMulVec x (star x)).trace = _
  rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm]

theorem bp_kernel {W : State n m} (hw : IsProductPositive W) (i j : Fin n)
    (x : Fin m → ℂ) (hx : matBlock W i i *ᵥ x = 0) :
    star x ⬝ᵥ matBlock W i j *ᵥ x = 0 := by
  let G := choiMap W (vecMulVec x (star x))
  have hg : G.PosSemidef := choiMap_posSemidef hw.1 hw.2 (posSemidef_vecMulVec_self_star x)
  have he : G i i = 0 := by unfold G; rw [choi_vec,hx,dotProduct_zero]
  have hv : star (Pi.single i (1:ℂ)) ⬝ᵥ G *ᵥ Pi.single i (1:ℂ) = 0 := by
    simp [mulVec,dotProduct,Pi.single_apply,ite_mul,mul_ite,apply_ite (star : ℂ → ℂ),he]
  have hz := congrFun (hg.dotProduct_mulVec_zero_iff.mp hv) j
  rw [← choi_vec]
  simpa [G,mulVec,dotProduct,Pi.single_apply,mul_ite] using hz

theorem Tight.kills {W A : State n m} (h : Tight W A) {i j : Fin n}
    (hne : i ≠ j) {x : Fin m → ℂ} (hx : matBlock W i i *ᵥ x = 0) :
    matBlock W i j *ᵥ x = 0 := by
  let y := matBlock W i j *ᵥ x
  have hy : matBlock W i i *ᵥ y = 0 := by
    rw [show y = matBlock W i j *ᵥ x from rfl,mulVec_mulVec,h.disjoint hne,zero_mulVec]
  let C := matBlock W i j
  have he : star y ⬝ᵥ C *ᵥ x = 0 := by
    refine Compress.linear_isolate _ _ (star x ⬝ᵥ C *ᵥ y) _
      (bp_kernel h.bp i j y hy) (bp_kernel h.bp i j x hx) ?_
    intro t
    have hz : matBlock W i i *ᵥ (y + t • x) = 0 := by
      rw [mulVec_add,Matrix.mulVec_smul,hx,hy,smul_zero,add_zero]
    have hh := bp_kernel h.bp i j _ hz
    rw [star_add,star_smul,add_dotProduct,smul_dotProduct,mulVec_add,Matrix.mulVec_smul,
      dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,
      smul_eq_mul,smul_eq_mul] at hh
    exact hh
  change star y ⬝ᵥ y = 0 at he
  rw [star_dot_self_eq,Complex.ofReal_eq_zero,pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)] at he
  change y = 0
  simpa [vn] using he

end Kondra

end OpenQuantumProblem15

end

/- OQP15.KondraFilter -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Kondra
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress GurvitsBarnum
variable {n m : ℕ}

theorem filtered_blocks (hm : 0 < m) {W : State n m} (hw : IsProductPositive W)
    (B : Sq m) {X : Sq m} (hx : Contr.Bdd 1 X) (i j : Fin n) :
    2*(Bᴴ * matBlock W i j * B * X).trace.re ≤
      (Bᴴ * matBlock W i i * B).trace.re + (Bᴴ * matBlock W j j * B).trace.re := by
  let T := (1 : Sq n) ⊗ₖ B
  have hp : IsProductPositive (Tᴴ * W * T) := by
    refine ⟨?_,fun a b => ?_⟩
    · rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
        hw.1.eq,Matrix.mul_assoc]
    change 0 ≤ (L (Tᴴ*W*T) a b a b).re
    unfold T
    rw [moved_L]
    exact hw.2 _ _
  have he (k l) : matBlock (Tᴴ*W*T) k l = Bᴴ * matBlock W k l * B := by
    unfold T
    rw [conjTranspose_kronecker,conjTranspose_one]
    ext a b : 2
    exact Witness.kron_mul_mul_apply Bᴴ B W k l a b
  have hh := choi_bound hm hp hx j i
  change 2*(matBlock (Tᴴ*W*T) i j*X).trace.re ≤
    (matBlock (Tᴴ*W*T) j j*1).trace.re + (matBlock (Tᴴ*W*T) i i*1).trace.re at hh
  rw [mul_one,mul_one,he,he,he,add_comm] at hh
  exact hh

theorem Tight.common_unit {W A : State n m} (h : Tight W A) {i j : Fin n}
    {x : Fin m → ℂ} (hu : star x ⬝ᵥ x = 1)
    (hi : matBlock W i j *ᵥ x = 0) (hj : matBlock W j i *ᵥ x = 0) :
    matBlock W i i *ᵥ x = 0 := by
  let P := vecMulVec x (star x)
  let B := (1 : Sq m) - P
  have hp : Pᴴ = P := (posSemidef_vecMulVec_self_star x).isHermitian.eq
  have hb : Bᴴ = B := by unfold B; rw [conjTranspose_sub,conjTranspose_one,hp]
  have hsq : B*B = B := by
    have hh : P*P = P := by
      have he : P *ᵥ x = x := by
        ext a
        simp only [P,mulVec,dotProduct,vecMulVec_apply,mul_assoc,← Finset.mul_sum]
        rw [show (∑ b, (star x) b * x b) = 1 from hu,mul_one]
      change P * vecMulVec x (star x) = _
      rw [mul_vecMulVec,he]
    unfold B; rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,one_mul,one_mul,mul_one,hh]
    abel
  have hm (C : Sq m) (hc : C *ᵥ x = 0) : C*B = C := by
    unfold B; rw [Matrix.mul_sub,mul_one]
    unfold P
    rw [mul_vecMulVec,hc]
    simp
  have hl := congrArg conjTranspose (hm _ hj)
  rw [conjTranspose_mul,hb,block_adj h.bp.1] at hl
  have hh := filtered_blocks h.hm h.bp B (bdd_block h.bdd j i) i j
  rw [hb,hl,hm _ hi] at hh
  have he (C : Sq m) : (B*C*B).trace = C.trace - star x ⬝ᵥ C *ᵥ x := by
    rw [trace_mul_cycle,hsq,trace_mul_comm]
    unfold B P
    rw [Matrix.mul_sub,mul_one,trace_sub,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  rw [he,he,Complex.sub_re,Complex.sub_re] at hh
  have hz := h.eq j i
  change (matBlock W j j * 1).trace.re + (matBlock W i i * 1).trace.re -
    2*(matBlock W i j*matBlock A j i).trace.re = 0 at hz
  rw [mul_one,mul_one] at hz
  have h1 : (matBlock W i i).PosSemidef := piece_pos h.bp i
  have h2 : (matBlock W j j).PosSemidef := piece_pos h.bp j
  have h3 := Complex.nonneg_iff.mp (h1.dotProduct_mulVec_nonneg x)
  apply h1.dotProduct_mulVec_zero_iff.mp
  exact Complex.ext (by rw [Complex.zero_re]; linarith only [h3.1,hh,hz,
    (Complex.nonneg_iff.mp (h2.dotProduct_mulVec_nonneg x)).1]) h3.2.symm

end Kondra

end OpenQuantumProblem15

end

/- OQP15.KondraRanges -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Kondra
open PurityContact _root_.OpenQuantumProblem15.Maximal GurvitsBarnum GurvitsBarnum.Contr
variable {n m : ℕ}

theorem split_range {B : Sq m} (hb : B.IsHermitian) (x : Fin m → ℂ) :
    ∃ y, B *ᵥ (x - B *ᵥ y) = 0 := by
  obtain ⟨U,d,hu,he⟩ := exists_cdiag_of_isHermitian hb
  let f := fun i => (d i:ℂ)
  let C := cdiag U f⁻¹
  refine ⟨C *ᵥ x,?_⟩
  rw [mulVec_sub,mulVec_mulVec,mulVec_mulVec]
  have h : B*B*C = B := by
    change B = cdiag U f at he
    unfold C
    rw [he,cdiag_mul hu,cdiag_mul hu]
    congr 1
    funext i
    simp only [Pi.mul_apply,Pi.inv_apply]
    by_cases hz : f i = 0
    · simp [hz]
    rw [mul_assoc,mul_inv_cancel₀ hz,mul_one]
  rw [h,sub_self]

theorem range_zero {B : Sq m} (hb : B.IsHermitian) {x : Fin m → ℂ}
    (h : B *ᵥ (B *ᵥ x) = 0) : B *ᵥ x = 0 := by
  have he : vn (B *ᵥ x)^2 = 0 := by
    rw [vn_mulVec_sq,hb.eq,← mulVec_mulVec,h,dotProduct_zero,Complex.zero_re]
  have hz : vn (B *ᵥ x) = 0 := by nlinarith
  simpa [vn] using hz

namespace Tight
variable {W A : State n m}

theorem common (h : Tight W A) {i j : Fin n} {x : Fin m → ℂ}
    (hi : matBlock W i j *ᵥ x = 0) (hj : matBlock W j i *ᵥ x = 0) :
    matBlock W i i *ᵥ x = 0 := by
  by_cases hx : x = 0
  · rw [hx,mulVec_zero]
  obtain ⟨c,hc,hu⟩ := normalize_factor hx
  have hh := h.common_unit (i:=i) (j:=j) hu
    (by rw [Matrix.mulVec_smul,hi,smul_zero]) (by rw [Matrix.mulVec_smul,hj,smul_zero])
  rw [Matrix.mulVec_smul] at hh
  exact (smul_eq_zero.mp hh).resolve_left hc

theorem right_zero (h : Tight W A) {i j : Fin n} (hne : i ≠ j) :
    matBlock W i j * matBlock W j j = 0 := by
  have hh := congrArg conjTranspose (h.disjoint (Ne.symm hne))
  rwa [conjTranspose_mul,block_adj h.bp.1,block_adj h.bp.1,conjTranspose_zero] at hh

theorem orthogonal (h : Tight W A) {i j : Fin n} (hne : i ≠ j) (x : Fin m → ℂ) :
    matBlock W i i *ᵥ (matBlock W j j *ᵥ x) = 0 := by
  obtain ⟨y,hy⟩ := split_range (block_adj h.bp.1 i i) (matBlock W j j *ᵥ x)
  have he := h.kills hne hy
  rw [mulVec_sub,mulVec_mulVec,h.right_zero hne,zero_mulVec,zero_sub,neg_eq_zero] at he
  have hh := h.common he (by rw [mulVec_mulVec,h.right_zero (Ne.symm hne),zero_mulVec])
  rwa [mulVec_sub,hh,sub_zero] at hy

end Tight
end Kondra

end OpenQuantumProblem15

end

/- OQP15.KondraEquality -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Kondra
open PurityContact _root_.OpenQuantumProblem15.Maximal GurvitsBarnum
variable {n m : ℕ}

namespace Tight
variable {A W : State n m}

theorem match_vectors (h : Tight W A) (x : Fin n → Fin m → ℂ) :
    ∃ y : Fin m → ℂ, ∀ i j, matBlock W i j *ᵥ x i = matBlock W i j *ᵥ y := by
  choose z hz using fun i => split_range (block_adj h.bp.1 i i) (x i)
  let y := ∑ i, matBlock W i i *ᵥ z i
  have he (i) : matBlock W i i *ᵥ (x i - y) = 0 := by
    rw [mulVec_sub]
    unfold y
    rw [Matrix.mulVec_sum,Finset.sum_eq_single i]
    · simpa only [mulVec_sub] using hz i
    · exact fun j _ hj => h.orthogonal (Ne.symm hj) _
    · simp
  refine ⟨y,fun i j => ?_⟩
  apply sub_eq_zero.mp
  rw [← mulVec_sub]
  by_cases hij : i = j
  · subst j
    exact he i
  exact h.kills hij (he i)

theorem positive (h : Tight W A) : (partialTranspose W).PosSemidef := by
  let T := (partialTranspose W)ᵀ
  have ht : T.IsHermitian := (pt_hermitian h.bp.1).transpose
  suffices hh : T.PosSemidef by simpa [T] using hh.transpose
  refine PosSemidef.of_dotProduct_mulVec_nonneg ht fun u => ?_
  let x (i : Fin n) (k : Fin m) := u (i,k)
  obtain ⟨y,hy⟩ := h.match_vectors x
  have he (i j) : star (x i) ⬝ᵥ matBlock W j i *ᵥ x j =
      choiMap W (vecMulVec y (star y)) i j := by
    rw [choi_vec,hy j i,dotProduct_mulVec,dotProduct_mulVec (star y)]
    have hb (v) : star v ᵥ* matBlock W j i = star (matBlock W i j *ᵥ v) := by
      rw [star_mulVec,block_adj h.bp.1]
    rw [hb,hb,hy]
  have hv : star u ⬝ᵥ T *ᵥ u = ∑ i, ∑ j, star (x i) ⬝ᵥ matBlock W j i *ᵥ x j := by
    simp only [dotProduct,mulVec,Pi.star_apply,Fintype.sum_prod_type,Finset.mul_sum,
      T,partialTranspose,transpose_apply,x,matBlock_apply]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hv]
  simp only [he]
  have hp := choiMap_posSemidef h.bp.1 h.bp.2 (posSemidef_vecMulVec_self_star y)
  simpa [mulVec,dotProduct] using hp.dotProduct_mulVec_nonneg (fun _ => 1)

end Tight

theorem equality_pt (hm : 0 < m) {W A : State n m} (hw : IsProductPositive W)
    (ha : A.IsHermitian) (hb : Contr.Bdd 1 A)
    (ht : (W*A).trace.re = (n:ℝ)*W.trace.re) : (partialTranspose W).PosSemidef :=
  Tight.positive (W:=W) (A:=A) ⟨hm,hw,ha,hb,(dual_bound hm hw hb).2 ht⟩

end Kondra

end OpenQuantumProblem15

end
