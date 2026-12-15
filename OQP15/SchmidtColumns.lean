module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.SchmidtEntry

@[expose] public section

/- OQP15.SchmidtMask -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Schmidt
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra
variable {n m : ℕ} {R H : State n m} {v : Vec n m}

variable {e : Fin n ↪ Fin m} {s : Fin n → ℝ} {x y : Vec n m} {d : ℝ} {i j k l : Fin n}

noncomputable def mask (e : Fin n ↪ Fin m) (x : Vec n m) (u : Fin n → ℝ) (a : ℝ) :
    Vec n m := by
  classical
  exact fun p => if ∃ j, e j = p.2 ∧ u p.1 + u j = a then x p else 0

theorem mask_in (e : Fin n ↪ Fin m) (x : Vec n m) (u : Fin n → ℝ) (a : ℝ) (i j) :
    mask e x u a (i,e j) = if u i + u j = a then x (i,e j) else 0 := by
  classical
  simp [mask]

theorem mask_out (x : Vec n m) (u : Fin n → ℝ) (a : ℝ) (i) {b : Fin m}
    (hb : b ∉ Set.range e) : mask e x u a (i,b) = 0 := by
  have hh (j) : e j ≠ b := fun he => hb ⟨j,he⟩
  simp [mask,hh]

theorem mask_eigen (hx : Eigen (flipOp e s) d x) (u : Fin n → ℝ) (a : ℝ) :
    Eigen (flipOp e s) d (mask e x u a) := by
  unfold Eigen
  funext ⟨i,b⟩
  rw [Pi.smul_apply,smul_eq_mul]
  by_cases hb : b ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hb
    rw [inside,mask_in,mask_in,add_comm (u j)]
    split
    · exact entry hx i j
    · simp
  rw [outside _ _ _ hb,mask_out _ _ _ _ hb,mul_zero]

theorem mask_gradient (hx : Eigen (flipOp e s) d x) (u : Fin n → ℝ) (a : ℝ) :
    Eigen (gradient (diagV e s) (diagV e (u*s))) (2*d*a) (mask e x u a) := by
  unfold Eigen
  funext ⟨i,b⟩
  rw [Pi.smul_apply,smul_eq_mul]
  by_cases hb : b ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hb
    rw [derivative (mask_eigen hx u a),mask_in]
    split
    · rename_i h
      rw [h]
    · simp
  rw [mask_out _ _ _ _ hb,mul_zero,OrbitVariation.gradient,← diag_add,← diag_sub,
    sub_mulVec,Pi.sub_apply,outside _ _ _ hb,outside _ _ _ hb,sub_self]

theorem masked_unit (hx : Eigen (flipOp e s) d x) (h : x (i,e j) ≠ 0)
    (u : Fin n → ℝ) : ∃ w, star w ⬝ᵥ w = 1 ∧ Eigen (flipOp e s) d w ∧
      Eigen (gradient (diagV e s) (diagV e (u*s))) (2*d*(u i + u j)) w := by
  have hz : mask e x u (u i + u j) ≠ 0 := by
    intro he
    have hh := congrFun he (i,e j)
    rw [mask_in,ite_eq_left rfl,Pi.zero_apply] at hh
    exact h hh
  obtain ⟨c,hc⟩ := normalize hz
  rw [← Complex.coe_smul] at hc
  exact ⟨_,hc,(mask_eigen hx u _).smul _,(mask_gradient hx u _).smul _⟩

end Schmidt

end OpenQuantumProblem15

end

/- OQP15.SchmidtCollision -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Schmidt
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra
variable {n m : ℕ} {R H : State n m} {v : Vec n m}

variable {e : Fin n ↪ Fin m} {s : Fin n → ℝ} {x y : Vec n m} {d : ℝ} {i j k l : Fin n}

theorem distinct_dot {a b : ℝ} (hh : H.IsHermitian) (hx : Eigen H a x)
    (hy : Eigen H b y) (hne : a ≠ b) : star x ⬝ᵥ y = 0 := by
  have he := Kondra.move_dot hh x y
  rw [hx,hy,star_smul,smul_dotProduct,dotProduct_smul,
    Complex.star_def,Complex.conj_ofReal,smul_eq_mul,smul_eq_mul] at he
  exact (mul_eq_zero.mp (show ((a:ℂ)-b)*(star x ⬝ᵥ y) = 0 by
    rw [sub_mul,he,sub_self])).resolve_left
    (sub_ne_zero.mpr (Complex.ofReal_injective.ne hne))

theorem distinct_frame {a b : ℝ} (hh : H.IsHermitian) (hx : Eigen H a x)
    (hy : Eigen H b y) (hne : a ≠ b) (hu : star x ⬝ᵥ x = 1) (hw : star y ⬝ᵥ y = 1) :
    Frame x y :=
  ⟨hu,hw,distinct_dot hh hx hy hne,distinct_dot hh hy hx hne.symm⟩

theorem collision (h : Boundary R (diagV e s)) (hd : d ≠ 0)
    (nf : ¬ Flat R (flipOp e s) d) (hx : Eigen (flipOp e s) d x)
    (hy : Eigen (flipOp e s) d y) (hi : x (i,e j) ≠ 0) (hk : y (k,e l) ≠ 0)
    (u : Fin n → ℝ) : u i + u j = u k + u l := by
  by_contra hn
  have hne : 2*d*(u i + u j) ≠ 2*d*(u k + u l) :=
    fun he => hn (mul_left_cancel₀ (mul_ne_zero (by norm_num) hd) he)
  obtain ⟨z,hz,hf,hg⟩ := masked_unit hx hi u
  obtain ⟨w,hw,hf',hg'⟩ := masked_unit hy hk u
  obtain ⟨_,hr,ha,_,_,_,hv,_⟩ := h
  exact nf (flat_of_gradient hr ha hv hf hf' hg hg'
    (distinct_frame (gradient_herm _ _) hg hg' hne hz hw) hne)

theorem same_pair (h : ∀ u : Fin n → ℝ, u i + u j = u k + u l) :
    (i=k ∧ j=l) ∨ (i=l ∧ j=k) := by
  have ht (a b : Fin n) (he : ∀ u : Fin n → ℝ, u a = u b) : a = b := by
    by_contra hn
    simpa [(Ne.symm hn)] using he (fun r => if r=a then 1 else 0)
  by_cases hk : i=k
  · subst k
    exact Or.inl ⟨rfl,ht _ _ (fun u => add_left_cancel (h u))⟩
  have hl : i=l := by
    by_contra hn
    have hh := h (fun r => if r=i then 1 else 0)
    by_cases hj : j = i <;> norm_num [hj,Ne.symm hk,Ne.symm hn] at hh
  subst l
  exact Or.inr ⟨rfl,ht _ _ (fun u => add_left_cancel (by
    rw [h u,add_comm (u k)]))⟩

end Schmidt

end OpenQuantumProblem15

end

/- OQP15.SchmidtScalar -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Schmidt
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra
variable {n m : ℕ} {R H : State n m} {v : Vec n m}

variable {e : Fin n ↪ Fin m} {s : Fin n → ℝ} {x y : Vec n m} {d : ℝ} {i j k l : Fin n}

theorem unique_axis (h : Boundary R (diagV e s)) (hd : d ≠ 0)
    (nf : ¬ Flat R (flipOp e s) d) (hx : Eigen (flipOp e s) d x)
    (hy : Eigen (flipOp e s) d y) (hi : x (i,e j) ≠ 0) (hz : y (i,e j) = 0) :
    y = 0 := by
  by_contra hn
  obtain ⟨k,l,hk⟩ := some_entry hy hd hn
  rcases same_pair (collision h hd nf hx hy hi hk) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hk hz
  have he := entry hy j i
  rw [hz,mul_zero] at he
  exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr hd) hk) he.symm

theorem scalar (h : Boundary R (diagV e s)) (hd : d ≠ 0) :
    Flat R (flipOp e s) d := by
  by_contra nf
  apply nf
  intro x y hx hy hf
  obtain ⟨i,j,hi⟩ := some_entry hx hd (by
    intro hz
    have hh := hf.le
    simp [hz] at hh)
  let c := y (i,e j) / x (i,e j)
  have he := unique_axis h hd nf hx (hy.sub (hx.smul c)) hi (by
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hi,sub_self])
  have hy' := sub_eq_zero.mp he
  have hc := hf.lr
  rw [hy',dotProduct_smul,hf.le,smul_eq_mul,mul_one] at hc
  have hh := hf.ri
  rw [hy',hc,zero_smul,dotProduct_zero] at hh
  exact (zero_ne_one hh).elim

theorem diagonalized (h : Boundary R (diagV e s)) (hd : d ≠ 0)
    (hx : Eigen (flipOp e s) d x) (hu : star x ⬝ᵥ x = 1) :
    Eigen R (form R x).re x := by
  have hf := scalar h hd
  obtain ⟨_,hr,_,_,_,_,_,hc⟩ := h
  exact hf.eigen hr.1.isHermitian hc hx hu

end Schmidt

end OpenQuantumProblem15

end

/- OQP15.SchmidtPairs -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Schmidt
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra
variable {n m : ℕ} {R H : State n m} {v : Vec n m}

variable {e : Fin n ↪ Fin m} {s : Fin n → ℝ} {x y : Vec n m} {d : ℝ} {i j k l : Fin n}

noncomputable abbrev ket (e : Fin n ↪ Fin m) (i j : Fin n) := center i (e j)
noncomputable abbrev plusV (e : Fin n ↪ Fin m) (i j : Fin n) :=
  (SpectrumTest.q:ℂ) • (ket e i j + ket e j i)
noncomputable abbrev minusV (e : Fin n ↪ Fin m) (i j : Fin n) :=
  (SpectrumTest.q:ℂ) • (ket e i j - ket e j i)

theorem frame_ij (e : Fin n ↪ Fin m) (hne : i ≠ j) :
    Frame (ket e i j) (ket e j i) := by
  refine ⟨center_unit _ _,center_unit _ _,?_,?_⟩ <;>
    rw [coordinate] <;> simp [ket,center,hne,hne.symm]

theorem signed_frame (e : Fin n ↪ Fin m) (hne : i ≠ j) :
    Frame (plusV e i j) (minusV e i j) :=
  plus_minus (frame_ij e hne)

theorem flip_ket (e : Fin n ↪ Fin m) (s : Fin n → ℝ) (i j) :
    flipOp e s *ᵥ ket e i j = ((s i * s j : ℝ):ℂ) • ket e j i := by
  funext ⟨k,b⟩
  rw [center_col]
  simp only [flipOp,partialTranspose,proj,vecMulVec_apply,Pi.star_apply,
    diagV,Function.Embedding.apply_eq_iff_eq,Pi.smul_apply,smul_eq_mul,ket,center,
    Pi.single_apply,Prod.mk.injEq,Complex.ofReal_mul]
  by_cases hk : k=j <;> by_cases hb : e i = b <;>
    simp [hk,hb,eq_comm (a:=b),mul_comm]

theorem diag_eigen (e : Fin n ↪ Fin m) (s : Fin n → ℝ) (i) :
    Eigen (flipOp e s) (s i*s i) (ket e i i) := flip_ket e s i i

theorem plus_eigen (e : Fin n ↪ Fin m) (s : Fin n → ℝ) (i j) :
    Eigen (flipOp e s) (s i*s j) (plusV e i j) := by
  apply Eigen.smul
  rw [Eigen,mulVec_add,flip_ket,flip_ket,mul_comm (s j),add_comm,smul_add]

theorem minus_eigen (e : Fin n ↪ Fin m) (s : Fin n → ℝ) (i j) :
    Eigen (flipOp e s) (-(s i*s j)) (minusV e i j) := by
  apply Eigen.smul
  rw [Eigen,mulVec_sub,flip_ket,flip_ket,mul_comm (s j),← smul_sub,
    Complex.ofReal_neg,neg_smul,← smul_neg,neg_sub]

theorem zero_scalar (h : Boundary R (diagV e s)) (hi : s i ≠ 0) (hj : s j = 0) :
    Flat R (flipOp e s) 0 := by
  have hn : i ≠ j := by rintro rfl; exact hi hj
  let t : Fin n → ℝ := Pi.single j 1
  have ht : t i = 0 := by simp [t,hn]
  have ht' : t j = 1 := by simp [t]
  have hx : Eigen (flipOp e s) 0 (plusV e i j) := by
    simpa only [hj,mul_zero] using plus_eigen e s i j
  have hy : Eigen (flipOp e s) 0 (minusV e i j) := by
    simpa only [hj,mul_zero,neg_zero] using minus_eigen e s i j
  obtain ⟨_,hr,ha,_,_,_,hv,_⟩ := h
  refine flat_of_gradient hr ha hv (z:=diagV e t) (a:=2*s i) (b:=-(2*s i))
    hx hy ?_ ?_ (signed_frame e hn) (by intro he; apply hi; linarith)
  · rw [Eigen,OrbitVariation.gradient,← diag_add,← diag_sub,sub_mulVec,
      plus_eigen e (s+t),plus_eigen e (s-t),← sub_smul,← Complex.ofReal_sub]
    simp only [Pi.add_apply,Pi.sub_apply,hj,ht,ht']
    ring_nf
  · rw [Eigen,OrbitVariation.gradient,← diag_add,← diag_sub,sub_mulVec,
      minus_eigen e (s+t),minus_eigen e (s-t),← sub_smul,← Complex.ofReal_sub]
    simp only [Pi.add_apply,Pi.sub_apply,hj,ht,ht']
    ring_nf

end Schmidt

end OpenQuantumProblem15

end

/- OQP15.SchmidtOrder -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Schmidt
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra
variable {n m : ℕ} {R H : State n m} {v : Vec n m}

variable {e : Fin n ↪ Fin m} {s : Fin n → ℝ} {x y : Vec n m} {d : ℝ} {i j k l : Fin n}

theorem supported (h : Boundary R (diagV e s)) : ∃ i, s i ≠ 0 := by
  by_contra! hz
  have hh := h.2.2.2.2.1
  have he : diagV e s = 0 := by funext p; simp [diagV,hz]
  simp [he] at hh

theorem scalar_or_zero (h : Boundary R (diagV e s)) (hd : d = s i * s j ∨ d = -(s i * s j)) :
    Flat R (flipOp e s) d := by
  by_cases hn : d ≠ 0
  · exact scalar h hn
  push Not at hn
  subst d
  have hz : s i*s j = 0 := by rcases hd with hh|hh <;> linarith
  obtain ⟨k,hk⟩ := supported h
  rcases mul_eq_zero.mp hz with hi|hj
  · exact zero_scalar h hk hi
  · exact zero_scalar h hk hj

theorem flat_weight (h : Boundary R (diagV e s)) (hf : Flat R (flipOp e s) d)
    (hx : Eigen (flipOp e s) d x) (hy : Eigen (flipOp e s) d y)
    (hu : star x ⬝ᵥ x = 1) (hw : star y ⬝ᵥ y = 1) :
    (form R x).re = (form R y).re := by
  by_contra hn
  obtain ⟨_,hr,_,_,_,_,_,hc⟩ := h
  have hh := hr.1.isHermitian
  exact hn (hf _ _ hx hy (distinct_frame hh (hf.eigen hh hc hx hu)
    (hf.eigen hh hc hy hw) hn hu hw))

theorem ordered (h : Boundary R (diagV e s)) {b : ℝ} (hf : Flat R (flipOp e s) d)
    (hx : Eigen (flipOp e s) d x) (hy : Eigen (flipOp e s) b y)
    (hu : star x ⬝ᵥ x = 1) (hw : star y ⬝ᵥ y = 1) (hb : b ≤ d) :
    (form R x).re ≤ (form R y).re := by
  rcases hb.eq_or_lt with rfl|hlt
  · exact (flat_weight h hf hx hy hu hw).le
  obtain ⟨_,_,ha,_,_,_,hv,_⟩ := h
  exact reverse_order ha hv hx hy
    (distinct_frame (pt_hermitian (proj_hermitian _)) hx hy hlt.ne' hu hw) hlt

noncomputable def lower (R : State n m) (e : Fin n ↪ Fin m) (i j : Fin n) : ℝ :=
  if i=j then (form R (ket e i i)).re else (form R (plusV e i j)).re

noncomputable def upper (R : State n m) (e : Fin n ↪ Fin m) (i j : Fin n) : ℝ :=
  if i=j then (form R (ket e i i)).re else (form R (minusV e i j)).re

noncomputable def weight (R : State n m) (e : Fin n ↪ Fin m) (i j : Fin n) : ℝ :=
  (upper R e i j - lower R e i j)/2

theorem weight_self (R : State n m) (e : Fin n ↪ Fin m) (i) :
    weight R e i i = 0 := by simp [weight,upper,lower]

theorem lower_data (R : State n m) (e : Fin n ↪ Fin m) (s : Fin n → ℝ) (i j) :
    ∃ x, Eigen (flipOp e s) (s i*s j) x ∧ star x ⬝ᵥ x = 1 ∧
      lower R e i j = (form R x).re := by
  by_cases h : i=j
  · subst j
    exact ⟨_,diag_eigen e s i,center_unit _ _,by simp [lower]⟩
  exact ⟨_,plus_eigen e s i j,(signed_frame e h).le,by simp [lower,h]⟩

end Schmidt

end OpenQuantumProblem15

end

/- OQP15.SchmidtWeights -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Schmidt
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra
variable {n m : ℕ} {R H : State n m} {v : Vec n m}

variable {e : Fin n ↪ Fin m} {s : Fin n → ℝ} {x y : Vec n m} {d : ℝ} {i j k l : Fin n}

theorem flat_plus (h : Boundary R (diagV e s)) (i j) :
    Flat R (flipOp e s) (s i*s j) :=
  scalar_or_zero (i:=i) (j:=j) h (.inl rfl)

theorem flat_minus (h : Boundary R (diagV e s)) (i j) :
    Flat R (flipOp e s) (-(s i*s j)) :=
  scalar_or_zero (i:=i) (j:=j) h (.inr rfl)

theorem lower_pos (h : Boundary R (diagV e s)) (i j) : 0 < lower R e i j := by
  obtain ⟨x,_,hu,he⟩ := lower_data R e s i j
  rw [he]
  exact PurityContact.positive h.2.1.1 h.2.2.2.1 hu

theorem lower_order (h : Boundary R (diagV e s)) (hle : s k*s l ≤ s i*s j) :
    lower R e i j ≤ lower R e k l := by
  obtain ⟨x,hx,hu,he⟩ := lower_data R e s i j
  obtain ⟨y,hy,hw,he'⟩ := lower_data R e s k l
  rw [he,he']
  exact ordered h (flat_plus h i j) hx hy hu hw hle

theorem upper_order (h : Boundary R (diagV e s)) (hij : i ≠ j) (hkl : k ≠ l)
    (hle : s i*s j ≤ s k*s l) : upper R e i j ≤ upper R e k l := by
  rw [upper,ite_eq_right hij,upper,ite_eq_right hkl]
  exact ordered h (flat_minus h i j) (minus_eigen e s i j) (minus_eigen e s k l)
    (signed_frame e hij).ri (signed_frame e hkl).ri (neg_le_neg hle)

theorem weight_mono (h : Boundary R (diagV e s)) (hij : i ≠ j) (hkl : k ≠ l)
    (hle : s i*s j ≤ s k*s l) : weight R e i j ≤ weight R e k l :=
  div_le_div_of_nonneg_right (sub_le_sub (upper_order h hij hkl hle)
    (lower_order h hle)) (by norm_num)

theorem weight_symm (h : Boundary R (diagV e s)) (i j) :
    weight R e i j = weight R e j i := by
  by_cases hn : i=j
  · rw [hn]
  exact le_antisymm (weight_mono h hn (Ne.symm hn) (mul_comm _ _).le)
    (weight_mono h (Ne.symm hn) hn (mul_comm _ _).le)

theorem weight_nonneg (h : Boundary R (diagV e s)) (hs : ∀ i, 0 ≤ s i) (i j) :
    0 ≤ weight R e i j := by
  by_cases hn : i=j
  · rw [hn,weight_self]
  have hp := mul_nonneg (hs i) (hs j)
  rw [weight,upper,lower,ite_eq_right hn,ite_eq_right hn]
  exact div_nonneg (sub_nonneg.mpr (ordered h (flat_plus h i j)
    (plus_eigen e s i j) (minus_eigen e s i j)
    (signed_frame e hn).le (signed_frame e hn).ri (by linarith))) (by norm_num)

theorem weight_zero (h : Boundary R (diagV e s)) (hz : s i*s j = 0) :
    weight R e i j = 0 := by
  by_cases hn : i=j
  · rw [hn,weight_self]
  have hy : Eigen (flipOp e s) (s i*s j) (minusV e i j) := by
    simpa only [hz,neg_zero] using minus_eigen e s i j
  rw [weight,upper,lower,ite_eq_right hn,ite_eq_right hn,
    flat_weight h (flat_plus h i j) hy (plus_eigen e s i j)
      (signed_frame e hn).ri (signed_frame e hn).le,sub_self,zero_div]

end Schmidt

end OpenQuantumProblem15

end

/- OQP15.SchmidtColumns -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Schmidt
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra
variable {n m : ℕ} {R H : State n m} {v : Vec n m}

variable {e : Fin n ↪ Fin m} {s : Fin n → ℝ} {x y : Vec n m} {d : ℝ} {i j k l : Fin n}

theorem signed_sum (h : Boundary R (diagV e s)) (hn : i ≠ j) :
    R *ᵥ (ket e i j + ket e j i) = (lower R e i j:ℂ) • (ket e i j + ket e j i) := by
  have he := (flat_plus h i j).eigen h.2.1.1.isHermitian h.2.2.2.2.2.2.2
    (plus_eigen e s i j) (signed_frame e hn).le
  have hq : (SpectrumTest.q:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by have := SpectrumTest.qsq; intro hz; rw [hz] at this; norm_num at this)
  rw [lower,ite_eq_right hn]
  apply smul_right_injective _ hq
  dsimp only
  rw [← Matrix.mulVec_smul,he,smul_comm]

theorem signed_diff (h : Boundary R (diagV e s)) (hn : i ≠ j) :
    R *ᵥ (ket e i j - ket e j i) = (upper R e i j:ℂ) • (ket e i j - ket e j i) := by
  have he := (flat_minus h i j).eigen h.2.1.1.isHermitian h.2.2.2.2.2.2.2
    (minus_eigen e s i j) (signed_frame e hn).ri
  have hq : (SpectrumTest.q:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by have := SpectrumTest.qsq; intro hz; rw [hz] at this; norm_num at this)
  rw [upper,ite_eq_right hn]
  apply smul_right_injective _ hq
  dsimp only
  rw [← Matrix.mulVec_smul,he,smul_comm]

theorem column (h : Boundary R (diagV e s)) (i j) :
    R *ᵥ ket e i j =
      ((lower R e i j + weight R e i j : ℝ):ℂ) • ket e i j -
      (weight R e i j:ℂ) • ket e j i := by
  by_cases hn : i=j
  · subst j
    rw [weight_self,add_zero,Complex.ofReal_zero,zero_smul,sub_zero,lower,ite_eq_left rfl]
    exact (flat_plus h i i).eigen h.2.1.1.isHermitian h.2.2.2.2.2.2.2
      (diag_eigen e s i) (center_unit _ _)
  have he := signed_sum h hn
  have hf := signed_diff h hn
  rw [mulVec_add] at he
  rw [mulVec_sub] at hf
  funext p
  have hu := congrFun he p
  have hv := congrFun hf p
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,weight,Complex.ofReal_add,
    Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_ofNat] at hu hv ⊢
  linear_combination hu / 2 + hv / 2

theorem entry_R (h : Boundary R (diagV e s)) (i j k b) :
    R (k,b) (i,e j) =
      (if k=i ∧ b=e j then ((lower R e i j + weight R e i j : ℝ):ℂ) else 0) -
      (if k=j ∧ b=e i then (weight R e i j:ℂ) else 0) := by
  rw [← center_col R i (e j) (k,b),column h]
  simp [ket,center,Pi.single_apply,mul_ite]

end Schmidt

end OpenQuantumProblem15

end
