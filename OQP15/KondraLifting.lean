module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.KondraReduction

@[expose] public section

/- OQP15.KondraSwap -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Kondra
open PurityContact _root_.OpenQuantumProblem15.Maximal GurvitsBarnum GurvitsBarnum.Contr
variable {n m : ℕ}

noncomputable def line (v : Vec n m) (i : Fin n) (k : Fin m) := v (i,k)

structure Model (R A : State n m) (c : ℝ) : Prop where
  hn : 2 ≤ n
  hm : 2 ≤ m
  hc : 0 < c
  den : IsDensityMatrix R
  inv : R.det ≠ 0
  ppt : IsPPT R
  ctr : Bdd 1 A
  ha : A.IsHermitian
  eq : A = ((n:ℝ):ℂ) • (1 : State n m) - (c:ℂ) • R

theorem flip_bp {W : State n m} (hw : IsProductPositive W) :
    IsProductPositive (partialTranspose W) := by
  refine ⟨pt_hermitian hw.1,fun a b => ?_⟩
  change 0 ≤ (Compress.L (partialTranspose W) a b a b).re
  rw [Compress.transpose_L]
  exact hw.2 _ _

theorem bp_pos {W : State n m} (hw : W.PosSemidef) : IsProductPositive W :=
  ⟨hw.isHermitian,IsBlockPositive.of_posSemidef hw⟩

theorem tight_of_zero {W R A : State n m} {c : ℝ} (h : Model R A c)
    (hw : IsProductPositive W) (hg : (W*R).trace.re ≤ 0) : Tight W A := by
  have hm : 0 < m := by have := h.hm; omega
  obtain ⟨hb,he⟩ := dual_bound hm hw h.ctr
  refine ⟨hm,hw,h.ha,h.ctr,he (le_antisymm hb ?_)⟩
  rw [h.eq,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,mul_one,trace_sub,trace_smul,
    trace_smul,Complex.sub_re,smul_eq_mul,smul_eq_mul,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul]
  linarith only [mul_nonpos_of_nonneg_of_nonpos h.hc.le hg]

theorem attains {A : State n m} (ha : Bdd 1 A) {x y : Vec n m}
    (he : (star y ⬝ᵥ y).re + (star x ⬝ᵥ x).re = 2*(star y ⬝ᵥ A *ᵥ x).re) :
    A *ᵥ x = y := by
  let z := A *ᵥ x
  have hh : vn z ≤ vn x := by
    have hz : vn z^2 ≤ 1*vn z*vn x :=
      (vn_sq z).le.trans ((Complex.re_le_norm _).trans (ha z x))
    nlinarith [vn_nonneg z,vn_nonneg x]
  have hc : star z ⬝ᵥ y = star (star y ⬝ᵥ z) := by
    simp only [dotProduct,star_sum,star_mul,Pi.star_apply,star_star]
  have hz : vn (z-y)^2 = 0 := by
    have ht := vn_sq (z-y)
    rw [star_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,hc,Complex.sub_re,
      Complex.sub_re,Complex.sub_re,Complex.star_def,Complex.conj_re,← vn_sq] at ht
    change (star y ⬝ᵥ y).re + (star x ⬝ᵥ x).re = 2*(star y ⬝ᵥ z).re at he
    rw [← vn_sq x] at he
    nlinarith [vn_nonneg z]
  have hz' : vn (z-y) = 0 := by nlinarith
  have hzero (x : Vec n m) (hh : vn x = 0) : x = 0 := by simpa [vn] using hh
  exact sub_eq_zero.mp (hzero _ hz')

theorem flip_entry (v : Vec n m) (i j : Fin n) (X : Sq m) :
    choiMap (partialTranspose (proj v)) X i j =
      star (star (line v j)) ⬝ᵥ X *ᵥ star (line v i) := by
  simp only [choiMap_apply,partialTranspose,proj,vecMulVec_apply,Pi.star_apply,
    star_star,line,mulVec,dotProduct,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem Model.swap {R A : State n m} {c : ℝ} (h : Model R A c) {v : Vec n m}
    (hv : partialTranspose R *ᵥ v = 0) (i j : Fin n) :
    A *ᵥ inject j (star (line v i)) = inject i (star (line v j)) := by
  have ht := tight_of_zero h (flip_bp (bp_pos (posSemidef_vecMulVec_self_star v)))
    (by change (partialTranspose (proj v)*R).trace.re ≤ 0
        rw [OrbitVariation.kernel_trace,form,hv,dotProduct_zero,Complex.zero_re])
  have he := ht.eq i j
  change deficit (partialTranspose (proj v)) A i j = 0 at he
  rw [deficit,flip_entry,flip_entry,flip_entry,one_mulVec,one_mulVec,sub_eq_zero] at he
  apply attains h.ctr
  rw [inject_pair,← vn_sq,← vn_sq,inject_vn,inject_vn,vn_sq,vn_sq,add_comm]
  exact he

end Kondra

end OpenQuantumProblem15

end

/- OQP15.KondraLines -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Kondra
open PurityContact _root_.OpenQuantumProblem15.Maximal GurvitsBarnum GurvitsBarnum.Contr
variable {n m : ℕ} {R A : State n m} {c : ℝ} {v w : Vec n m}

theorem inject_dot (i j : Fin n) (x y : Fin m → ℂ) :
    star (inject i x) ⬝ᵥ inject j y = if i=j then star x ⬝ᵥ y else 0 := by
  by_cases h : i=j
  · subst j
    simp [inject,dotProduct,Fintype.sum_prod_type,apply_ite (star : ℂ → ℂ),ite_mul,
      Finset.sum_ite_irrel]
  simp [inject,dotProduct,Fintype.sum_prod_type,apply_ite (star : ℂ → ℂ),ite_mul,
    Finset.sum_ite_irrel,h,Ne.symm h]

theorem Model.line_inner (h : Model R A c) (hv : partialTranspose R *ᵥ v = 0)
    (hw : partialTranspose R *ᵥ w = 0) (i j : Fin n) :
    (n:ℂ) * (star (line v i) ⬝ᵥ line w j) = if i=j then star v ⬝ᵥ w else 0 := by
  have he (k : Fin n) : star (line v i) ⬝ᵥ line w j =
      if i=j then star (line v k) ⬝ᵥ line w k else 0 := by
    have hh := congrArg (fun z => star (inject j (star (line w k))) ⬝ᵥ z) (h.swap hv i k)
    rw [dotProduct_mulVec,← h.ha.eq,← star_mulVec,h.swap hw k j,inject_dot,inject_dot,
      ite_eq_left rfl,star_star,star_star,dotProduct_comm (line w j),dotProduct_comm (line w k)] at hh
    simpa only [eq_comm (a:=j) (b:=i)] using hh
  have hh := congrArg (fun f : Fin n → ℂ => ∑ i, f i) (funext he)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.sum_ite_irrel,
    Finset.sum_const_zero] at hh
  rw [hh]
  simp only [dotProduct,Pi.star_apply,Fintype.sum_prod_type,line]

theorem Model.block_action (h : Model R A c) (hv : partialTranspose R *ᵥ v = 0)
    (i j k : Fin n) :
    matBlock (partialTranspose A) i j *ᵥ line v k = if j=k then line v i else 0 := by
  funext a
  have he := congrArg star (congrFun (h.swap hv k i) (j,a))
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,inject,mul_ite,mul_zero,
    Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    star_sum,star_mul,Pi.star_apply,star_star,h.ha.apply,apply_ite (star : ℂ → ℂ),star_zero] at he
  simpa only [mulVec,dotProduct,matBlock_apply,partialTranspose,ite_apply,Pi.zero_apply,mul_comm]
    using he

end Kondra

end OpenQuantumProblem15

end

/- OQP15.KondraCopy -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Kondra
open PurityContact _root_.OpenQuantumProblem15.Maximal GurvitsBarnum
variable {n m : ℕ} {R A : State n m} {c : ℝ} {v w : Vec n m}

noncomputable def fiber (v : Vec n m) : Sq m :=
  ∑ i, (n:ℂ) • vecMulVec (line v i) (star (line v i))

noncomputable def liftB (n : ℕ) (B : Sq m) := (1 : Sq n) ⊗ₖ B

noncomputable def copyB (v : Vec n m) := liftB n (fiber v)

theorem fiber_herm (v : Vec n m) : (fiber v).IsHermitian := by
  rw [IsHermitian]
  simp only [fiber,conjTranspose_sum,conjTranspose_smul,star_natCast,
    (posSemidef_vecMulVec_self_star _).isHermitian.eq]

theorem copy_herm (v : Vec n m) : (copyB v).IsHermitian := by
  rw [IsHermitian,copyB,liftB,conjTranspose_kronecker,conjTranspose_one,(fiber_herm v).eq]

theorem lift_line (B : Sq m) (x : Vec n m) (i : Fin n) :
    line (liftB n B *ᵥ x) i = B *ᵥ line x i := by
  funext a
  simp only [line,liftB,kroneckerMap_apply,mulVec,dotProduct,Fintype.sum_prod_type]
  simp [Matrix.one_apply,ite_mul,Finset.sum_ite_irrel]

theorem lift_prod (B : Sq m) (x : Fin n → ℂ) (y : Fin m → ℂ) :
    liftB n B *ᵥ Pair.prod x y = Pair.prod x (B *ᵥ y) := by
  funext ⟨i,j⟩
  change line (liftB n B *ᵥ _) i j = _
  rw [lift_line]
  simp only [Pair.prod,line,mulVec,dotProduct,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Model.fiber_line (h : Model R A c) (hv : partialTranspose R *ᵥ v = 0)
    (hw : partialTranspose R *ᵥ w = 0) (j : Fin n) :
    fiber v *ᵥ line w j = (star v ⬝ᵥ w) • line v j := by
  simp only [fiber,Matrix.sum_mulVec,smul_mulVec,Compress.col_vec,smul_smul,
    h.line_inner hv hw,ite_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem Model.copy_vec (h : Model R A c) (hv : partialTranspose R *ᵥ v = 0)
    (hw : partialTranspose R *ᵥ w = 0) :
    copyB v *ᵥ w = (star v ⬝ᵥ w) • v := by
  funext ⟨i,j⟩
  exact congrFun ((lift_line (fiber v) w i).trans (h.fiber_line hv hw i)) j

theorem Model.copy_mul (h : Model R A c) (hv : partialTranspose R *ᵥ v = 0)
    (hw : partialTranspose R *ᵥ w = 0) (t : ℂ) (ht : star v ⬝ᵥ w = t)
    (hs : t = 0 ∨ v = w) :
    copyB v * copyB w = t • copyB w := by
  have he : fiber v * fiber w = t • fiber w := by
    conv_lhs => rhs; unfold fiber
    rw [Matrix.mul_sum]
    simp only [Matrix.mul_smul,mul_vecMulVec,h.fiber_line hv hw,ht]
    rcases hs with rfl|rfl
    · simp
    · unfold fiber
      ext a b : 2
      simp only [Matrix.smul_apply,Matrix.sum_apply,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  rw [copyB,copyB,liftB,liftB,← mul_kronecker_mul,one_mul,he]
  ext i j : 2
  simp only [kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul]
  ring

end Kondra

end OpenQuantumProblem15

end

/- OQP15.KondraSlice -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Kondra
open PurityContact _root_.OpenQuantumProblem15.Maximal GurvitsBarnum
variable {n m : ℕ} {R A : State n m} {c : ℝ} {v : Vec n m}

theorem block_lift (T : State n m) (B : Sq m) (i j : Fin n) :
    matBlock (T * liftB n B) i j = matBlock T i j * B := by
  ext a b : 2
  simp only [liftB,matBlock_apply,Matrix.mul_apply,kroneckerMap_apply,Fintype.sum_prod_type]
  simp [Matrix.one_apply,ite_mul,mul_ite,Finset.sum_ite_irrel]

theorem Model.copy_action (h : Model R A c) (hv : partialTranspose R *ᵥ v = 0) :
    partialTranspose A * copyB v = (n:ℂ) • proj v := by
  have he (i j) : matBlock (partialTranspose A * copyB v) i j =
      (n:ℂ) • vecMulVec (line v i) (star (line v j)) := by
    rw [copyB,block_lift,fiber,Matrix.mul_sum]
    rw [Finset.sum_eq_single j]
    · rw [Matrix.mul_smul,mul_vecMulVec,h.block_action hv,ite_eq_left rfl]
    · intro k _ hne
      rw [Matrix.mul_smul,mul_vecMulVec,h.block_action hv,ite_eq_right (Ne.symm hne)]
      simp
    · simp
  ext ⟨i,a⟩ ⟨j,b⟩ : 2
  exact congrArg (fun M => M a b) (he i j)

theorem Model.copy_state (h : Model R A c) (hv : partialTranspose R *ᵥ v = 0) :
    (c:ℂ) • (partialTranspose R * copyB v) = (n:ℂ) • (copyB v - proj v) := by
  have he : partialTranspose A = (n:ℂ) • 1 - (c:ℂ) • partialTranspose R := by
    rw [h.eq,pt_sub,pt_smul,pt_smul]
    have hi : partialTranspose (1 : State n m) = 1 := by
      ext ⟨i,j⟩ ⟨k,l⟩ : 2
      simp only [partialTranspose,Matrix.one_apply,Prod.mk.injEq,eq_comm (a:=l) (b:=j)]
    rw [hi]
    simp
  have hh := h.copy_action hv
  rw [he,Matrix.sub_mul,Matrix.smul_mul,one_mul,Matrix.smul_mul] at hh
  rw [smul_sub]
  rw [← hh]
  abel

theorem Model.copy_commutes (h : Model R A c) (hv : partialTranspose R *ᵥ v = 0) :
    copyB v * partialTranspose R = partialTranspose R * copyB v := by
  have hh := congrArg conjTranspose (h.copy_state hv)
  rw [conjTranspose_smul,conjTranspose_mul,(copy_herm v).eq,h.ppt.isHermitian.eq,
    conjTranspose_smul,conjTranspose_sub,(copy_herm v).eq,(proj_hermitian v).eq,
    star_natCast,Complex.star_def,Complex.conj_ofReal,← h.copy_state hv] at hh
  exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr h.hc.ne') hh

end Kondra

end OpenQuantumProblem15

end

/- OQP15.KondraFamily -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Kondra
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress
variable {n m : ℕ} {R A : State n m} {c : ℝ} {S : Finset (Vec n m)} {v : Vec n m}

structure Family (R : State n m) (S : Finset (Vec n m)) : Prop where
  ker : ∀ v ∈ S, partialTranspose R *ᵥ v = 0
  unit : ∀ v ∈ S, star v ⬝ᵥ v = 1
  orth : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → star v ⬝ᵥ w = 0

def Free (S : Finset (Vec n m)) (x : Fin n → ℂ) (y : Fin m → ℂ) :=
  ∀ v ∈ S, phi v x y = 0

structure Allowed (S : Finset (Vec n m)) (H : State n m) : Prop where
  herm : H.IsHermitian
  kill : ∀ v ∈ S, H *ᵥ v = 0
  pos : ∀ x y, Free S x y → 0 ≤ (form H (Pair.prod x y)).re

noncomputable def rest (S : Finset (Vec n m)) := (1 : State n m) - ∑ v ∈ S, copyB v
noncomputable def outside (S : Finset (Vec n m)) := (1 : Sq m) - ∑ v ∈ S, fiber v

theorem rest_herm (S : Finset (Vec n m)) : (rest S).IsHermitian := by
  rw [IsHermitian,rest,conjTranspose_sub,conjTranspose_one,conjTranspose_sum]
  simp only [(copy_herm _).eq]

theorem rest_prod (S : Finset (Vec n m)) (x y) :
    rest S *ᵥ Pair.prod x y = Pair.prod x (outside S *ᵥ y) := by
  simp only [rest,outside,copyB,sub_mulVec,one_mulVec,Matrix.sum_mulVec,lift_prod]
  funext p
  simp only [Pi.sub_apply,Finset.sum_apply,Pair.prod,mul_sub,Finset.mul_sum]

theorem Model.copy_on (h : Model R A c) (hs : Family R S) (hv : v ∈ S)
    (w : Vec n m) (hw : w ∈ S) :
    copyB v *ᵥ w = if v=w then w else 0 := by
  rw [h.copy_vec (hs.ker _ hv) (hs.ker _ hw)]
  split
  · next he => subst w; rw [hs.unit _ hv,one_smul]
  · next he => rw [hs.orth _ hv _ hw he,zero_smul]

theorem Model.rest_kill (h : Model R A c) (hs : Family R S) (hv : v ∈ S) :
    rest S *ᵥ v = 0 := by
  rw [rest,sub_mulVec,one_mulVec,Matrix.sum_mulVec,Finset.sum_eq_single v]
  · rw [h.copy_on hs hv v hv,ite_eq_left rfl,sub_self]
  · exact fun w hw he => by rw [h.copy_on hs hw v hv,ite_eq_right he]
  · exact fun he => (he hv).elim

theorem Model.rest_copy (h : Model R A c) (hs : Family R S) (hv : v ∈ S) :
    rest S * copyB v = 0 := by
  rw [rest,Matrix.sub_mul,one_mul,Matrix.sum_mul,Finset.sum_eq_single v]
  · rw [h.copy_mul (hs.ker _ hv) (hs.ker _ hv) 1 (hs.unit _ hv) (Or.inr rfl),one_smul,sub_self]
  · intro w hw he
    rw [h.copy_mul (hs.ker _ hw) (hs.ker _ hv) 0 (hs.orth _ hw _ hv he) (Or.inl rfl),zero_smul]
  · exact fun he => (he hv).elim

theorem Model.rest_sq (h : Model R A c) (hs : Family R S) :
    rest S * rest S = rest S := by
  conv_lhs => rhs; unfold rest
  rw [Matrix.mul_sub,mul_one,Matrix.mul_sum,Finset.sum_eq_zero (fun _ hv => h.rest_copy hs hv),sub_zero]

theorem Model.rest_comm (h : Model R A c) (hs : Family R S) :
    rest S * partialTranspose R = partialTranspose R * rest S := by
  rw [rest,Matrix.sub_mul,Matrix.mul_sub,one_mul,mul_one,Matrix.sum_mul,Matrix.mul_sum]
  exact congrArg (partialTranspose R - ·) (Finset.sum_congr rfl fun v hv => h.copy_commutes (hs.ker v hv))

end Kondra

end OpenQuantumProblem15

end

/- OQP15.KondraRestriction -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Kondra
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress
variable {n m : ℕ} {R A H : State n m} {c : ℝ} {S : Finset (Vec n m)} {v w : Vec n m}

theorem move_dot {P : State n m} (hp : P.IsHermitian) (x y) :
    star x ⬝ᵥ P *ᵥ y = star (P *ᵥ x) ⬝ᵥ y := by
  rw [star_mulVec,hp.eq,dotProduct_mulVec]

theorem sandwich {P : State n m} (hp : P.IsHermitian) (H : State n m) (x y) :
    pairing (P*H*P) x y = pairing H (P *ᵥ x) (P *ᵥ y) := by
  rw [pairing,← mulVec_mulVec,← mulVec_mulVec,move_dot hp]
  rfl

theorem Model.free_rest (h : Model R A c) (hs : Family R S) (x y) :
    Free S x (outside S *ᵥ y) := by
  intro u hu
  rw [phi,← rest_prod,move_dot (rest_herm S),h.rest_kill hs hu,star_zero,zero_dotProduct]

theorem Model.free_copy (h : Model R A c) (hs : Family R S) (hv : v ∈ S)
    (x y) (hy : phi v x y = 0) : Free S x (fiber v *ᵥ y) := by
  intro u hu
  rw [phi,← lift_prod]
  change star u ⬝ᵥ copyB v *ᵥ _ = 0
  rw [move_dot (copy_herm v),h.copy_on hs hv u hu]
  split
  · next he => subst u; exact hy
  · rw [star_zero,zero_dotProduct]

theorem sandwich_herm {P : State n m} (hp : P.IsHermitian) (hh : H.IsHermitian) :
    (P*H*P).IsHermitian := by
  rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,hp.eq,hh.eq,Matrix.mul_assoc]

theorem Model.rest_bp (h : Model R A c) (hs : Family R S) (ha : Allowed S H) :
    IsProductPositive (rest S*H*rest S) := by
  refine ⟨sandwich_herm (rest_herm S) ha.herm,fun x y => ?_⟩
  change 0 ≤ (pairing _ (Pair.prod x y) (Pair.prod x y)).re
  rw [sandwich (rest_herm S),rest_prod]
  exact ha.pos _ _ (h.free_rest hs x y)

theorem Model.copy_positive (h : Model R A c) (hs : Family R S) (ha : Allowed S H)
    (hv : v ∈ S) (ht : (copyB v*H*copyB v).trace.re ≤ 0) :
    copyB v*H*copyB v = 0 := by
  by_contra hn
  have he := kernel_entangled h.den h.inv (hs.unit _ hv) (hs.ker _ hv)
  refine face_impossible (H:=copyB v*H*copyB v) ⟨sandwich_herm (copy_herm v) ha.herm,
    ?_,ht,hn,?_⟩ he (hs.unit _ hv)
  · rw [← mulVec_mulVec,h.copy_on hs hv v hv,ite_eq_left rfl,← mulVec_mulVec,
      ha.kill _ hv,mulVec_zero]
  · intro x b y
    change 0 ≤ (pairing _ (Pair.prod x _) (Pair.prod x _)).re
    rw [sandwich (copy_herm v),copyB,lift_prod]
    exact ha.pos _ _ (h.free_copy hs hv x _ (skew_zero v x b y))

end Kondra

end OpenQuantumProblem15

end

/- OQP15.KondraSplitting -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Kondra
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress
variable {n m : ℕ} {R A H : State n m} {c : ℝ} {S : Finset (Vec n m)} {v w : Vec n m}

theorem coupling {P T : State n m} (hp : P*P=P) (ht : P*T=T*P) (H : State n m) :
    (P*H*P*T).trace = (H*(T*P)).trace := by
  rw [Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm P,Matrix.mul_assoc,ht,
    Matrix.mul_assoc T,hp]

theorem Model.copy_cost (h : Model R A c) (hs : Family R S) (ha : Allowed S H)
    (hv : v ∈ S) :
    c * (H*(partialTranspose R*copyB v)).trace.re =
      (n:ℝ)*(copyB v*H*copyB v).trace.re := by
  have he : copyB v*copyB v = copyB v := by
    rw [h.copy_mul (hs.ker _ hv) (hs.ker _ hv) 1 (hs.unit _ hv) (Or.inr rfl),one_smul]
  have hz : H * proj v = 0 := by rw [proj,mul_vecMulVec,ha.kill _ hv]; simp
  have ht : (copyB v*H*copyB v).trace = (H*copyB v).trace := by
    rw [trace_mul_cycle,he,trace_mul_comm]
  rw [ht,← Complex.re_ofReal_mul,← smul_eq_mul,← trace_smul,← Matrix.mul_smul,
    h.copy_state (hs.ker _ hv),Matrix.mul_smul,Matrix.mul_sub,hz,sub_zero,
    trace_smul,smul_eq_mul]
  simp

theorem Model.rest_nonneg (h : Model R A c) (hs : Family R S) (ha : Allowed S H) :
    0 ≤ (H*(partialTranspose R*rest S)).trace.re := by
  rw [← coupling (h.rest_sq hs) (h.rest_comm hs)]
  have hw := flip_bp (h.rest_bp hs ha)
  have he := (dual_bound (by have := h.hm; omega : 0 < m) hw h.ctr).1
  rw [h.eq,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,mul_one,trace_sub,trace_smul,
    trace_smul,Complex.sub_re,smul_eq_mul,smul_eq_mul,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul] at he
  have hh := pt_trace_pair (rest S*H*rest S) (partialTranspose R)
  rw [pt_invol] at hh
  rw [← hh]
  exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ c * _) h.hc

theorem Model.split (h : Model R A c) (hs : Family R S) (ha : Allowed S H)
    (hg : (H*partialTranspose R).trace.re ≤ 0) :
    (∀ v ∈ S, copyB v * H * copyB v = 0) ∧
    (rest S*H*rest S*partialTranspose R).trace.re ≤ 0 := by
  let f (v) := (H*(partialTranspose R*copyB v)).trace.re
  have hf (v) (hv : v ∈ S) (ht : f v ≤ 0) : copyB v*H*copyB v = 0 := by
    apply h.copy_positive hs ha hv
    have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by have := h.hn; omega)
    apply nonpos_of_mul_nonpos_right _ hn
    rw [← h.copy_cost hs ha hv]
    exact mul_nonpos_of_nonneg_of_nonpos h.hc.le ht
  have hn (v) (hv : v ∈ S) : 0 ≤ f v := by
    by_contra! hlt
    have hh := h.copy_cost hs ha hv
    rw [hf v hv hlt.le,trace_zero,Complex.zero_re,mul_zero] at hh
    exact (mul_neg_of_pos_of_neg h.hc hlt).ne hh
  have he : (H*(partialTranspose R*rest S)).trace.re =
      (H*partialTranspose R).trace.re - ∑ v ∈ S, f v := by
    simp only [f,rest,Matrix.mul_sub,Matrix.mul_sum,mul_one,trace_sub,trace_sum,
      Complex.sub_re,Complex.re_sum]
  have hh := h.rest_nonneg hs ha
  rw [he] at hh
  constructor
  · intro v hv
    exact hf _ hv ((Finset.single_le_sum hn hv).trans (by linarith))
  · rw [coupling (h.rest_sq hs) (h.rest_comm hs),he]
    exact sub_nonpos.mpr (hg.trans (Finset.sum_nonneg hn))

end Kondra

end OpenQuantumProblem15

end

/- OQP15.KondraCross -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Kondra
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress
variable {n m : ℕ} {R A H : State n m} {c : ℝ} {S : Finset (Vec n m)} {v w : Vec n m}

theorem right_zero (H : State n m) (x y : Vec n m)
    (hy : pairing H y y = 0)
    (h : ∀ t : ℂ, 0 ≤ (pairing H (x+t • y) (x+t • y)).re) (hh : H.IsHermitian) :
    pairing H x y = 0 := by
  have he : pairing H y x = star (pairing H x y) := by
    rw [pairing,move_dot hh,pairing]
    simp only [dotProduct,star_sum,star_mul,Pi.star_apply,star_star]
  have hs (t : ℂ) := h t
  simp only [pair_left,pair_right,hy,mul_zero,add_zero,he,Complex.star_def,Complex.add_re,
    Complex.mul_re,Complex.conj_re,Complex.conj_im] at hs
  have hr : 2*(pairing H x y).re = 0 := by
    apply OrbitVariation.slope (u:=(pairing H x x).re)
    intro t
    have hg := hs (t:ℂ)
    simp only [Complex.ofReal_re,Complex.ofReal_im] at hg
    linarith
  have hi : -2*(pairing H x y).im = 0 := by
    apply OrbitVariation.slope (u:=(pairing H x x).re)
    intro t
    have hg := hs ⟨0,t⟩
    linarith
  exact Complex.ext (by rw [Complex.zero_re]; linarith) (by rw [Complex.zero_im]; linarith)

theorem Allowed.cross (ha : Allowed S H) (x y z)
    (hy : Free S x y) (hz : Free S x z)
    (he : pairing H (Pair.prod x z) (Pair.prod x z) = 0) :
    pairing H (Pair.prod x y) (Pair.prod x z) = 0 := by
  refine right_zero H _ _ he (fun t => ?_) ha.herm
  have hf : Free S x (y+t • z) := by
    intro u hu
    rw [phi_right,hy _ hu,hz _ hu,mul_zero,add_zero]
  have hh : Pair.prod x (y+t • z) = Pair.prod x y+t • Pair.prod x z := by
    funext p
    simp only [Pair.prod,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [← hh]
  exact ha.pos _ _ hf

theorem separate_charts (G : State n m) (v w : Vec n m)
    (he : ∀ x a b d e, pairing G (chart v x a b) (chart w x d e) = 0)
    (x a b y d e) : pairing G (chart v x a b) (chart w y d e) = 0 := by
  let u := Pair.prod x (skew v y a b) + Pair.prod y (skew v x a b)
  let z := Pair.prod x (skew w y d e) + Pair.prod y (skew w x d e)
  apply quadratic_isolate _ (pairing G u z) (pairing G (chart v y a b) (chart w x d e))
  intro t
  have hp := he (x+t • y) a b d e
  have hn := he (x+(-t) • y) a b d e
  rw [chart_mix,chart_mix w] at hp hn
  simp only [pair_left,pair_right,star_neg,star_pow,he] at hp hn
  unfold u z
  linear_combination hp / 2 + hn / 2

end Kondra

end OpenQuantumProblem15

end

/- OQP15.KondraAnnihilation -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Kondra
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress
variable {n m : ℕ} {R A H : State n m} {c : ℝ} {S : Finset (Vec n m)} {v w : Vec n m}

theorem adj_pair (G : State n m) (x y) :
    star (Gᴴ *ᵥ x) ⬝ᵥ y = pairing G x y := by
  rw [star_mulVec,conjTranspose_conjTranspose,← dotProduct_mulVec]
  rfl

theorem extinct (G : State n m) (hv : EntangledVector v) (hw : EntangledVector w)
    (hu : star v ⬝ᵥ v = 1) (ht : star w ⬝ᵥ w = 1)
    (hl : Gᴴ *ᵥ v = 0) (hr : G *ᵥ w = 0)
    (he : ∀ x a b d e, pairing G (chart v x a b) (chart w x d e) = 0) : G = 0 := by
  have hh (x a b) : Gᴴ *ᵥ chart v x a b = 0 := by
    apply chart_span hw ht
    · rw [adj_pair,pairing,hr,dotProduct_zero]
    intro y d e
    rw [adj_pair]
    exact separate_charts G v w he x a b y d e
  have hn (z) : G *ᵥ z = 0 := by
    have eq (y) : star (G *ᵥ z) ⬝ᵥ y = star z ⬝ᵥ (Gᴴ *ᵥ y) := by
      rw [star_mulVec,← dotProduct_mulVec]
    apply chart_span hv hu
    · rw [eq,hl,dotProduct_zero]
    intro x a b
    rw [eq,hh,dotProduct_zero]
  ext i j : 2
  simpa [Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite] using
    congrFun (hn (Pi.single j (1:ℂ))) i

theorem Model.extinct (h : Model R A c) (hs : Family R S) (ha : Allowed S H)
    (hv : v ∈ S) (hw : w ∈ S) (B : Sq m)
    (hb : (liftB n B).IsHermitian)
    (hz : H *ᵥ (liftB n B *ᵥ v) = 0)
    (hf : ∀ x y, phi v x y = 0 → Free S x (B *ᵥ y))
    (ht : copyB w * H * copyB w = 0) : liftB n B * H * copyB w = 0 := by
  refine Kondra.extinct _ (kernel_entangled h.den h.inv (hs.unit _ hv) (hs.ker _ hv))
    (kernel_entangled h.den h.inv (hs.unit _ hw) (hs.ker _ hw)) (hs.unit _ hv) (hs.unit _ hw)
    ?_ ?_ ?_
  · rw [conjTranspose_mul,conjTranspose_mul,(copy_herm w).eq,ha.herm.eq,hb.eq,
      ← mulVec_mulVec,← mulVec_mulVec,hz,mulVec_zero]
  · rw [← mulVec_mulVec,h.copy_on hs hw w hw,ite_eq_left rfl,
      ← mulVec_mulVec,ha.kill _ hw,mulVec_zero]
  intro x a b d e
  have he := sandwich (copy_herm w) H (chart w x d e) (chart w x d e)
  rw [ht] at he
  have hh : pairing H (copyB w *ᵥ chart w x d e) (copyB w *ᵥ chart w x d e) = 0 := by
    rw [← he,pairing,zero_mulVec,dotProduct_zero]
  rw [pairing,← mulVec_mulVec,← mulVec_mulVec,move_dot hb]
  simp only [copyB,chart,lift_prod] at hh ⊢
  exact ha.cross _ _ _ (hf _ _ (skew_zero v x a b))
    (h.free_copy hs hw _ _ (skew_zero w x d e)) hh

end Kondra

end OpenQuantumProblem15

end

/- OQP15.KondraSupportLimit -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Kondra
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress
variable {n m : ℕ} {R A H : State n m} {c : ℝ} {S : Finset (Vec n m)} {v w : Vec n m}

theorem rest_eq (S : Finset (Vec n m)) : liftB n (outside S) = rest S := by
  ext ⟨i,a⟩ ⟨j,b⟩ : 2
  simp only [rest,copyB,liftB,outside,Matrix.sub_apply,Matrix.sum_apply,kroneckerMap_apply,
    mul_sub,Finset.mul_sum,Matrix.one_apply,Prod.mk.injEq]
  simp [ite_and,ite_mul]
  split_ifs <;> rfl

theorem Model.erase (h : Model R A c) (hs : Family R S) (ha : Allowed S H)
    (ht : ∀ v ∈ S, copyB v*H*copyB v = 0) : rest S*H*rest S = H := by
  have he (w) (hw : w ∈ S) : H * copyB w = 0 := by
    have hh : rest S*H*copyB w = 0 := by
      rw [← rest_eq]
      refine h.extinct hs ha hw hw _ ?_ ?_ (fun x y _ => h.free_rest hs x y) (ht w hw)
      · rw [rest_eq]
        exact rest_herm S
      · rw [rest_eq,h.rest_kill hs hw,mulVec_zero]
    have hz (v) (hv : v ∈ S) : copyB v*H*copyB w = 0 := by
      refine h.extinct hs ha hv hw (fiber v) (copy_herm v) ?_
        (h.free_copy hs hv) (ht w hw)
      change H *ᵥ (copyB v *ᵥ v) = 0
      rw [h.copy_on hs hv v hv,ite_eq_left rfl,ha.kill _ hv]
    rw [rest,Matrix.sub_mul,one_mul,Matrix.sub_mul,Matrix.sum_mul,Matrix.sum_mul,
      Finset.sum_eq_zero hz,sub_zero] at hh
    exact hh
  have hh : H * rest S = H := by
    rw [rest,Matrix.mul_sub,mul_one,Matrix.mul_sum,Finset.sum_eq_zero he,sub_zero]
  have hl := congrArg conjTranspose hh
  rw [conjTranspose_mul,(rest_herm S).eq,ha.herm.eq] at hl
  rw [hl,hh]

theorem Model.support (h : Model R A c) (hs : Family R S) (ha : Allowed S H)
    (hg : (H*partialTranspose R).trace.re ≤ 0) :
    H.PosSemidef ∧ partialTranspose R * H = 0 := by
  have he := h.erase hs ha (h.split hs ha hg).1
  have hb := h.rest_bp hs ha
  rw [he] at hb
  have hh := pt_trace_pair H (partialTranspose R)
  rw [pt_invol] at hh
  have ht := tight_of_zero h (flip_bp hb) (by rwa [hh])
  have hp : H.PosSemidef := ht.positive
  exact ⟨hp,kill_positive h.ppt hp (by rwa [trace_mul_comm])⟩

end Kondra

end OpenQuantumProblem15

end

/- OQP15.KondraPivot -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Kondra
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress
variable {n m : ℕ} {R A H : State n m} {c : ℝ} {S : Finset (Vec n m)} {v w : Vec n m}

theorem eigen_positive {H : State n m} (hp : H.PosSemidef) (hn : H ≠ 0) :
    ∃ (v : Vec n m) (t : ℝ), star v ⬝ᵥ v = 1 ∧ 0 < t ∧ H *ᵥ v = (t:ℂ) • v := by
  obtain ⟨U,d,hu,he⟩ := GurvitsBarnum.Contr.exists_cdiag_of_isHermitian hp.isHermitian
  let D := diagonal (fun i => (d i:ℂ))
  change H = U * D * Uᴴ at he
  have hm : H*U = U*D := by rw [he,Matrix.mul_assoc,hu,mul_one]
  have hh : ∃ i, d i ≠ 0 := by
    by_contra! h
    exact hn (by rw [he]; simp [D,h])
  obtain ⟨i,hi⟩ := hh
  have hd := hp.conjTranspose_mul_mul_same U
  rw [Matrix.mul_assoc,hm,← Matrix.mul_assoc,hu,one_mul] at hd
  refine ⟨fun k => U k i,d i,?_,?_,?_⟩
  · have hh := col_pair U 1 i
    rwa [one_mulVec,mul_one,hu,one_apply_eq] at hh
  · have hh : 0 ≤ d i := by
      simpa [D] using (Complex.nonneg_iff.mp (hd.diag_nonneg (i:=i))).1
    exact lt_of_le_of_ne hh (Ne.symm hi)
  · funext j
    change (H*U) j i = (d i:ℂ)*U j i
    rw [hm]
    simp [D,mul_comm]

theorem dot_flip (x y : Vec n m) : star x ⬝ᵥ y = star (star y ⬝ᵥ x) := by
  simp only [dotProduct,star_sum,Pi.star_apply,star_mul,star_star]

theorem Model.pivot (h : Model R A c) (hs : Family R S) (ha : Allowed S H)
    (hg : (H*partialTranspose R).trace.re ≤ 0) (hn : H ≠ 0) :
    ∃ v : Vec n m, v ∉ S ∧ Family R (insert v S) ∧
      ∃ t : ℝ, 0 < t ∧ H *ᵥ v = (t:ℂ) • v := by
  obtain ⟨hp,hk⟩ := h.support hs ha hg
  obtain ⟨v,t,hu,ht,he⟩ := eigen_positive hp hn
  have ht' : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hv : partialTranspose R *ᵥ v = 0 := by
    have hh : partialTranspose R *ᵥ (H *ᵥ v) = 0 := by rw [mulVec_mulVec,hk,zero_mulVec]
    rw [he,Matrix.mulVec_smul] at hh
    exact (smul_eq_zero.mp hh).resolve_left ht'
  have ho (w) (hw : w ∈ S) : star w ⬝ᵥ v = 0 := by
    have hh := move_dot ha.herm w v
    rw [ha.kill w hw,he,star_zero,zero_dotProduct,dotProduct_smul,smul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left ht'
  have hne : v ∉ S := fun hh => one_ne_zero (hu.symm.trans (ho v hh))
  refine ⟨v,hne,⟨?_,?_,?_⟩,t,ht,he⟩
  · intro a ha'
    rcases Finset.mem_insert.mp ha' with rfl|haS
    · exact hv
    exact hs.ker _ haS
  · intro a ha'
    rcases Finset.mem_insert.mp ha' with rfl|haS
    · exact hu
    exact hs.unit _ haS
  · intro a ha' b hb hab
    rcases Finset.mem_insert.mp ha' with rfl|haS
    · rcases Finset.mem_insert.mp hb with rfl|hbS
      · exact (hab rfl).elim
      rw [dot_flip,ho b hbS,star_zero]
    rcases Finset.mem_insert.mp hb with rfl|hbS
    · exact ho _ haS
    exact hs.orth _ haS _ hbS hab

end Kondra

end OpenQuantumProblem15

end

/- OQP15.KondraLifting -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Kondra
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress
variable {n m : ℕ} {R A H : State n m} {c : ℝ} {S : Finset (Vec n m)} {v w : Vec n m}

theorem phi_line (v : Vec n m) (x : Fin n → ℂ) (y : Fin m → ℂ) :
    phi v x y = ∑ i, x i * (star (line v i) ⬝ᵥ y) := by
  simp only [phi,dotProduct,Fintype.sum_prod_type,Pair.prod,line,Pi.star_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem Model.free_pivot (h : Model R A c) (hs : Family R (insert v S))
    (hv : v ∉ S) {x : Fin n → ℂ} (hx : x ≠ 0) :
    ∃ b : Fin m → ℂ, Free S x b ∧ phi v x b ≠ 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := h.hn; omega)
  have he (w) (hw : w ∈ insert v S) :
      (n:ℂ)*phi w x (line v j) = x j * (star w ⬝ᵥ v) := by
    rw [phi_line,Finset.mul_sum]
    simp only [mul_left_comm (n:ℂ) (x _),h.line_inner (hs.ker _ hw)
      (hs.ker v (Finset.mem_insert_self _ _)),mul_ite,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  refine ⟨line v j,fun w hw => ?_,fun hz => ?_⟩
  · have hh := he w (Finset.mem_insert_of_mem hw)
    rw [hs.orth _ (Finset.mem_insert_of_mem hw) _ (Finset.mem_insert_self _ _)
      (fun he' => hv (he' ▸ hw)),mul_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left hn
  · have hh := he v (Finset.mem_insert_self _ _)
    rw [hz,mul_zero,hs.unit v (Finset.mem_insert_self _ _),mul_one] at hh
    exact hj hh.symm

theorem Family.size (hs : Family R S) : S.card ≤ n*m := by
  let P := ∑ v ∈ S, proj v
  have hp : P.IsHermitian := by
    rw [IsHermitian]
    simp only [P,conjTranspose_sum,(proj_hermitian _).eq]
  have he (w) (hw : w ∈ S) : P *ᵥ w = w := by
    unfold P
    rw [Matrix.sum_mulVec,Finset.sum_eq_single w]
    · rw [proj,dyad_vec,hs.unit w hw,one_smul]
    · intro v hv hne
      rw [proj,dyad_vec,hs.orth _ hv _ hw hne,zero_smul]
    exact fun hn => (hn hw).elim
  have hsq : P*P = P := by
    conv_lhs => rhs; unfold P
    rw [Matrix.mul_sum]
    exact Finset.sum_congr rfl fun w hw => by rw [proj,mul_vecMulVec,he w hw]
  have hh : (1-P).PosSemidef := by
    have hz := PosSemidef.one.conjTranspose_mul_mul_same (1-P)
    rwa [mul_one,conjTranspose_sub,conjTranspose_one,hp.eq,Matrix.sub_mul,one_mul,
      Matrix.mul_sub,mul_one,hsq,sub_self,sub_zero] at hz
  have ht : P.trace = S.card := by
    have ha (v) (hv : v ∈ S) : (proj v).trace = 1 := by
      rw [proj,trace_vecMulVec,dotProduct_comm,hs.unit _ hv]
    unfold P
    rw [trace_sum,Finset.sum_congr rfl ha]
    simp
  have hb := (Complex.nonneg_iff.mp hh.trace_nonneg).1
  rw [trace_sub,trace_one,ht,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    Complex.sub_re,Complex.natCast_re,Complex.natCast_re,sub_nonneg] at hb
  exact_mod_cast hb

end Kondra

end OpenQuantumProblem15

end
