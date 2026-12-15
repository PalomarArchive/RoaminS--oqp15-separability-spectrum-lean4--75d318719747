module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.SchmidtIsometry

@[expose] public section

/- OQP15.SchmidtDiagonal -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Schmidt
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra
variable {n m : ℕ} {R H : State n m} {v : Vec n m}

noncomputable def mat (v : Vec n m) : Matrix (Fin n) (Fin m) ℂ := fun i j => v (i,j)

noncomputable def diagV (e : Fin n ↪ Fin m) (s : Fin n → ℝ) : Vec n m :=
  fun p => if e p.1 = p.2 then (s p.1:ℂ) else 0

theorem mat_action (B : Sq n) (C : Sq m) (v : Vec n m) :
    mat ((B ⊗ₖ C) *ᵥ v) = B*mat v*Cᵀ := by
  ext i j : 2
  simp only [mat,mulVec,dotProduct,Fintype.sum_prod_type,kroneckerMap_apply,
    Matrix.mul_apply,transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem row_inner (x : Vec n m) (i j : Fin n) :
    star (line x i) ⬝ᵥ line x j = (mat x * (mat x)ᴴ) j i := by
  simp only [dotProduct,Pi.star_apply,line,mat,Matrix.mul_apply,conjTranspose_apply,mul_comm]

theorem gram_diagonal (v : Vec n m) :
    ∃ B ∈ unitaryGroup (Fin n) ℂ, ∃ d : Fin n → ℝ, (∀ i, 0 ≤ d i) ∧
      (B * mat v) * (B * mat v)ᴴ = diagonal (fun i => (d i:ℂ)) := by
  have hp := posSemidef_self_mul_conjTranspose (mat v)
  obtain ⟨U,d,hu,he⟩ := GurvitsBarnum.Contr.exists_cdiag_of_isHermitian hp.isHermitian
  have hh : Uᴴ ∈ unitaryGroup _ ℂ := by
    rw [mem_unitaryGroup_iff]
    change Uᴴ * (Uᴴ)ᴴ = 1
    rwa [conjTranspose_conjTranspose]
  have hc : (Uᴴ * mat v) * (Uᴴ * mat v)ᴴ = diagonal (fun i => (d i:ℂ)) := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
      Matrix.mul_assoc Uᴴ,he]
    change Uᴴ * (U * _ * Uᴴ) * U = _
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hu,one_mul,Matrix.mul_assoc,hu,mul_one]
  refine ⟨Uᴴ,hh,d,fun i => ?_,hc⟩
  have hd := posSemidef_self_mul_conjTranspose (Uᴴ * mat v)
  rw [hc] at hd
  simpa using (Complex.nonneg_iff.mp (hd.diag_nonneg (i:=i))).1

theorem diag_row (e : Fin n ↪ Fin m) (s : Fin n → ℝ) (i j : Fin n) :
    star (line (diagV e s) i) ⬝ᵥ line (diagV e s) j =
      if j=i then ((s j^2:ℝ):ℂ) else 0 := by
  by_cases h : j=i
  · subst j
    simp [line,diagV,dotProduct,ite_mul,apply_ite (star : ℂ → ℂ),sq]
  simp [line,diagV,dotProduct,ite_mul,apply_ite (star : ℂ → ℂ),h,Ne.symm h]

theorem schmidt (e : Fin n ↪ Fin m) (v : Vec n m) :
    ∃ B ∈ unitaryGroup (Fin n) ℂ, ∃ C ∈ unitaryGroup (Fin m) ℂ,
      ∃ s : Fin n → ℝ, (∀ i, 0 ≤ s i) ∧ (B ⊗ₖ C) *ᵥ v = diagV e s := by
  obtain ⟨B,hb,d,hd,he⟩ := gram_diagonal v
  let s := fun i => Real.sqrt (d i)
  let x : Vec n m := (B ⊗ₖ (1 : Sq m)) *ᵥ v
  have hx : mat x = B*mat v := by unfold x; rw [mat_action,transpose_one,Matrix.mul_one]
  have hg (i j) : star (line x i) ⬝ᵥ line x j =
      star (line (diagV e s) i) ⬝ᵥ line (diagV e s) j := by
    rw [row_inner,hx,he,diagonal_apply,diag_row]
    simp only [s,Real.sq_sqrt (hd _)]
  obtain ⟨C,hc,h⟩ := align_all _ _ hg (fun i j hij => by
    rw [diag_row,ite_eq_right (Ne.symm hij)]) Finset.univ
  refine ⟨B,hb,C,hc,s,fun _ => Real.sqrt_nonneg _,?_⟩
  funext ⟨i,j⟩
  change mat ((B ⊗ₖ C) *ᵥ v) i j = _
  rw [mat_action,← hx]
  simpa only [line,mat,Matrix.mul_apply,transpose_apply,mulVec,dotProduct,mul_comm]
    using congrFun (h i (Finset.mem_univ _)) j

end Schmidt

end OpenQuantumProblem15

end

/- OQP15.SchmidtLocal -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Schmidt
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra
variable {n m : ℕ} {R H : State n m} {v : Vec n m}

variable {B : Sq n} {C : Sq m}

noncomputable def conjB (C : Sq m) := (Cᴴ)ᵀ

theorem conjB_unit (hc : C ∈ unitaryGroup _ ℂ) : conjB C ∈ unitaryGroup _ ℂ := by
  apply mem_unitaryGroup_iff.mpr
  ext i j : 2
  have he := congrArg star (congrArg (fun M : Sq m => M i j) (mem_unitaryGroup_iff.mp hc))
  simpa [conjB,Matrix.mul_apply,Matrix.star_apply,conjTranspose_apply,Matrix.one_apply,
    star_sum,star_mul',apply_ite (star : ℂ → ℂ)] using he

theorem tensor_unit (hb : B ∈ unitaryGroup _ ℂ) (hc : C ∈ unitaryGroup _ ℂ) :
    B ⊗ₖ C ∈ unitaryGroup _ ℂ := by
  rw [mem_unitaryGroup_iff']
  change (B ⊗ₖ C)ᴴ * _ = _
  rw [conjTranspose_kronecker,← mul_kronecker_mul,
    show Bᴴ*B=1 from mem_unitaryGroup_iff'.mp hb,
    show Cᴴ*C=1 from mem_unitaryGroup_iff'.mp hc,one_kronecker_one]

theorem local_pt (B : Sq n) (C : Sq m) (R : State n m) :
    partialTranspose ((B ⊗ₖ conjB C)*R*star (B ⊗ₖ conjB C)) =
    (B ⊗ₖ C)*partialTranspose R*star (B ⊗ₖ C) := by
  ext ⟨i,a⟩ ⟨j,b⟩ : 2
  simp only [partialTranspose,Matrix.mul_apply,Matrix.star_apply,Fintype.sum_prod_type,
    kroneckerMap_apply,conjB,transpose_apply,conjTranspose_apply,star_mul,star_star,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem rotate_pair {U : State n m} (hu : U ∈ unitaryGroup _ ℂ) (W R : State n m) :
    (U*W*star U*(U*R*star U)).trace = (W*R).trace := by
  have he : U*W*star U*(U*R*star U) = U*(W*R)*star U := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U,mem_unitaryGroup_iff'.mp hu,Matrix.one_mul]
  rw [he,trace_mul_cycle,mem_unitaryGroup_iff'.mp hu,one_mul]

theorem rotated_bp (B : Sq n) (C : Sq m) {W : State n m} (hw : IsProductPositive W) :
    IsProductPositive ((B ⊗ₖ C)*W*star (B ⊗ₖ C)) := by
  refine ⟨?_,fun a b => ?_⟩
  · rw [IsHermitian]
    change ((B ⊗ₖ C)*W*(B ⊗ₖ C)ᴴ)ᴴ = _
    rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,hw.1.eq,
      ← Matrix.mul_assoc]
    rfl
  change 0 ≤ (L ((B ⊗ₖ C)*W*(B ⊗ₖ C)ᴴ) a b a b).re
  have he : (Bᴴ ⊗ₖ Cᴴ)ᴴ = B ⊗ₖ C := by simp [conjTranspose_kronecker]
  have hh := moved_L Bᴴ Cᴴ W a b
  rw [he] at hh
  rw [conjTranspose_kronecker,hh]
  exact hw.2 _ _

theorem local_closure (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hb : B ∈ unitaryGroup _ ℂ) (hc : C ∈ unitaryGroup _ ℂ)
    (hp : R ∈ closure (pptBad n m)) :
    (B ⊗ₖ conjB C)*R*star (B ⊗ₖ conjB C) ∈ closure (pptBad n m) := by
  let U := B ⊗ₖ conjB C
  have hu := tensor_unit hb (conjB_unit hc)
  let f (X : State n m) := U*X*star U
  have h : Continuous f := (continuous_const.mul continuous_id).mul continuous_const
  refine (show closure (pptBad n m) ⊆ f ⁻¹' closure (pptBad n m) from ?_) hp
  refine closure_minimal ?_ (isClosed_closure.preimage h)
  rintro X ⟨hx,ht,he⟩
  apply subset_closure
  refine ⟨Bridge.isDensityMatrix_conj hx hu,?_,fun hs => ?_⟩
  · change IsPPT ((B ⊗ₖ conjB C)*X*star (B ⊗ₖ conjB C))
    rw [IsPPT,local_pt]
    exact ht.mul_mul_conjTranspose_same _
  obtain ⟨W,hw,_,hg⟩ := separate (by omega : 0 < n) (by omega : 0 < m) hx he
  have hh := no_detection (rotated_bp B (conjB C) hw) hs
  unfold f U at hh
  rw [rotate_pair hu] at hh
  exact hg.not_ge hh

end Schmidt

end OpenQuantumProblem15

end

/- OQP15.SchmidtReduction -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Schmidt
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra
variable {n m : ℕ} {R H : State n m} {v : Vec n m}

theorem normal_form (e : Fin n ↪ Fin m) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (h : Boundary R v) : ∃ T s, (∀ i, 0 ≤ s i) ∧ Boundary T (diagV e s) := by
  obtain ⟨B,hb,C,hc,s,hs,he⟩ := schmidt e v
  obtain ⟨hp,hr,ha,hd,hv,_,hk,_⟩ := h
  let U := B ⊗ₖ conjB C
  let V := B ⊗ₖ C
  have hu : U ∈ unitaryGroup _ ℂ := tensor_unit hb (conjB_unit hc)
  have hw : V ∈ unitaryGroup _ ℂ := tensor_unit hb hc
  have hr' := Bridge.isDensityMatrix_conj hr hu
  have ha' := PurityContact.rotation ha hu
  have hd' : (U*R*star U).det ≠ 0 := by
    have hh := congrArg Matrix.det (mem_unitaryGroup_iff.mp hu)
    rw [det_mul,det_one] at hh
    rw [det_mul,det_mul,mul_right_comm,hh,one_mul]
    exact hd
  have hv' : star (V *ᵥ v) ⬝ᵥ V *ᵥ v = 1 := by
    rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec,
      show Vᴴ*V = 1 from mem_unitaryGroup_iff'.mp hw,one_mulVec,hv]
  have hk' : partialTranspose (U*R*star U) *ᵥ (V *ᵥ v) = 0 := by
    change partialTranspose ((B ⊗ₖ conjB C)*R*star (B ⊗ₖ conjB C)) *ᵥ _ = _
    rw [local_pt,mulVec_mulVec,Matrix.mul_assoc,mem_unitaryGroup_iff'.mp hw,
      Matrix.mul_one,← mulVec_mulVec,hk,mulVec_zero]
  refine ⟨U*R*star U,s,hs,?_⟩
  rw [← he]
  exact ⟨local_closure hn hm hb hc hp,hr',ha',hd',hv',kernel_entangled hr' hd' hv' hk',
    hk',kernel_commutes hr' ha' hk'⟩

end Schmidt

end OpenQuantumProblem15

end

/- OQP15.SchmidtEntry -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Schmidt
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra
variable {n m : ℕ} {R H : State n m} {v : Vec n m}

variable {e : Fin n ↪ Fin m} {s : Fin n → ℝ} {x y : Vec n m} {d : ℝ} {i j k l : Fin n}

noncomputable abbrev flipOp (e : Fin n ↪ Fin m) (s : Fin n → ℝ) :=
  partialTranspose (proj (diagV e s))

theorem inside (e : Fin n ↪ Fin m) (s : Fin n → ℝ) (x : Vec n m) (i j : Fin n) :
    (flipOp e s *ᵥ x) (i,e j) = (s i:ℂ) * (s j:ℂ) * x (j,e i) := by
  simp [flipOp,partialTranspose,proj,vecMulVec_apply,diagV,mulVec,dotProduct,
    Fintype.sum_prod_type,apply_ite (star : ℂ → ℂ),ite_mul,mul_ite]

theorem outside (s : Fin n → ℝ) (x : Vec n m) (i : Fin n) {b : Fin m}
    (hb : b ∉ Set.range e) : (flipOp e s *ᵥ x) (i,b) = 0 := by
  have hh (j) : e j ≠ b := fun he => hb ⟨j,he⟩
  simp [flipOp,partialTranspose,proj,vecMulVec_apply,diagV,mulVec,dotProduct,hh]

theorem entry (hx : Eigen (flipOp e s) d x) (i j) :
    (s i:ℂ) * (s j:ℂ) * x (j,e i) = (d:ℂ) * x (i,e j) := by
  rw [← inside,hx,Pi.smul_apply,smul_eq_mul]

theorem outer_zero (hx : Eigen (flipOp e s) d x) (hd : d ≠ 0)
    (i : Fin n) {b : Fin m} (hb : b ∉ Set.range e) : x (i,b) = 0 := by
  have hh := outside s x i hb
  rw [hx,Pi.smul_apply,smul_eq_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (Complex.ofReal_ne_zero.mpr hd)

theorem some_entry (hx : Eigen (flipOp e s) d x) (hd : d ≠ 0) (h : x ≠ 0) :
    ∃ i j, x (i,e j) ≠ 0 := by
  by_contra! hh
  apply h
  funext ⟨i,b⟩
  by_cases hb : b ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hb
    exact hh i j
  exact outer_zero hx hd i hb

theorem diag_add (e : Fin n ↪ Fin m) (s t : Fin n → ℝ) :
    diagV e (s+t) = diagV e s + diagV e t := by
  funext p
  simp only [Pi.add_apply,diagV,Complex.ofReal_add]
  split <;> simp

theorem diag_sub (e : Fin n ↪ Fin m) (s t : Fin n → ℝ) :
    diagV e (s-t) = diagV e s - diagV e t := by
  funext p
  simp only [Pi.sub_apply,diagV,Complex.ofReal_sub]
  split <;> simp

theorem derivative (hx : Eigen (flipOp e s) d x) (u : Fin n → ℝ) (i j) :
    (gradient (diagV e s) (diagV e (u*s)) *ᵥ x) (i,e j) =
    ((2*d*(u i + u j) : ℝ):ℂ) * x (i,e j) := by
  rw [OrbitVariation.gradient,← diag_add,← diag_sub,sub_mulVec,Pi.sub_apply,inside,inside]
  simp only [Complex.ofReal_mul,Complex.ofReal_add,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,
    Complex.ofReal_sub,Complex.ofReal_ofNat]
  linear_combination 2 * ((u i:ℂ)+(u j:ℂ)) * entry hx i j

end Schmidt

end OpenQuantumProblem15

end
