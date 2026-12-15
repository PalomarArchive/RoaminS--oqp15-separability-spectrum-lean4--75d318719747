module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.RankContact
public import OQP15.Pivot

@[expose] public section

/- OQP15.RankAdd -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Compress
open PurityContact

variable {n m : ℕ}

theorem add0 (W : State n m) (a b x y z) :
    L W (a+z) b x y = L W a b x y + L W z b x y := by
  simp only [L,dotProduct,mulVec,Pi.star_apply,Pair.prod,Pi.add_apply,star_add,star_mul,
    add_mul,Finset.sum_add_distrib]

theorem scale0 (W : State n m) (a b x y) (t : ℂ) :
    L W (t • a) b x y = star t * L W a b x y := by
  simp only [L,dotProduct,mulVec,Pi.star_apply,Pair.prod,Pi.smul_apply,smul_eq_mul,star_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem add1 (W : State n m) (a b x y z) :
    L W a (b+z) x y = L W a b x y + L W a z x y := by
  simp only [L,dotProduct,mulVec,Pi.star_apply,Pair.prod,Pi.add_apply,star_add,star_mul,
    mul_add,add_mul,Finset.sum_add_distrib]

theorem add2 (W : State n m) (a b x y z) :
    L W a b (x+z) y = L W a b x y + L W a b z y := by
  simp only [L,dotProduct,mulVec,Pi.star_apply,Pair.prod,Pi.add_apply,
    mul_add,add_mul,Finset.sum_add_distrib]

theorem scale2 (W : State n m) (a b x y) (t : ℂ) :
    L W a b (t • x) y = t * L W a b x y := by
  simp only [L,dotProduct,mulVec,Pi.star_apply,Pair.prod,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem add3 (W : State n m) (a b x y z) :
    L W a b x (y+z) = L W a b x y + L W a b x z := by
  simp only [L,dotProduct,mulVec,Pi.star_apply,Pair.prod,Pi.add_apply,
    mul_add,Finset.sum_add_distrib]

theorem alternative {X : Type*} [Add X] (P Q : X → Prop)
    (hp : ∀ x y, P (x+y) → P y → P x)
    (hq : ∀ x y, Q (x+y) → Q x → Q y)
    (h : ∀ x, P x ∨ Q x) : (∀ x, P x) ∨ ∀ x, Q x := by
  by_cases ha : ∀ x, P x
  · exact Or.inl ha
  push Not at ha
  obtain ⟨x,hx⟩ := ha
  right
  intro y
  by_contra hy
  exact (h (x+y)).elim (fun e => hx (hp x y e ((h y).resolve_right hy)))
    (fun e => hy (hq x y e ((h x).resolve_left hx)))

theorem uniform_choice {X Y : Type*} [Add X] [Add Y] (A B : X → Y → ℂ)
    (ha : ∀ x z y, A (x+z) y = A x y + A z y)
    (hb : ∀ x z y, B (x+z) y = B x y + B z y)
    (hc : ∀ x y z, A x (y+z) = A x y + A x z)
    (hd : ∀ x y z, B x (y+z) = B x y + B x z)
    (h : ∀ x y, A x y = 0 ∨ B x y = 0) : (∀ x y, A x y = 0) ∨ ∀ x y, B x y = 0 := by
  apply alternative (fun x => ∀ y, A x y = 0) (fun x => ∀ y, B x y = 0)
  · intro x z hx hz y
    simpa only [ha,hz,add_zero] using hx y
  · intro x z hx hz y
    simpa only [hb,hz,zero_add] using hx y
  intro x
  apply alternative _ _ _ _ (h x)
  · intro y z hy hz
    simpa only [hc,hz,add_zero] using hy
  · intro y z hy hz
    simpa only [hd,hz,zero_add] using hy

end Compress
end OpenQuantumProblem15

end

/- OQP15.Centered -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Compress
open PurityContact

variable {n m : ℕ} {W : State n m} {a x : Fin n → ℂ} {b : Fin m → ℂ}

theorem centered_gram (hw : IsProductPositive W) (ht : W.trace = 1)
    (he : (W*W).trace.re = 1) (hc : L W a b a b ≠ 0) (hx : L W a b x b = 0)
    (y : Fin m → ℂ) :
    ∀ t : ℂ, L W a b a b*(star t*t)* L W (x+t • a) y (x+t • a) y =
      norm2 (star t*L W a b x y+t*L W x b a y+star t*t*L W a b a y) := by
  have hh := gram' hw ht he b a x
  rw [hx,zero_mul] at hh
  have hz := (mul_eq_zero.mp hh).resolve_left hc
  have hh' := gram hw ht he x b y
  rw [hz,zero_mul] at hh'
  have hu : L W x b x y = 0 :=
    (mul_eq_zero.mp hh'.symm).elim id (fun e => star_eq_zero.mp e)
  have hv : L W x b a b = 0 := by rw [← adj hw.1,hx,star_zero]
  intro t
  have hp := gram hw ht he (x+t • a) b y
  have e1 : L W (x+t • a) b (x+t • a) b = L W a b a b*(star t*t) := by
    simp only [add0,add2,scale0,scale2,hx,hv,hz]
    ring
  have e2 : L W (x+t • a) b (x+t • a) y =
      star t*L W a b x y+t*L W x b a y+star t*t*L W a b a y := by
    simp only [add0,add2,scale0,scale2,hu]
    ring
  rw [e1,e2] at hp
  exact hp

theorem centered_split (hw : IsProductPositive W) (ht : W.trace = 1)
    (he : (W*W).trace.re = 1) (hc : L W a b a b ≠ 0) (hx : L W a b x b = 0)
    (y : Fin m → ℂ) :
    (L W a b a b * L W x y x y = norm2 (L W a b x y) ∧ L W x b a y = 0) ∨
    (L W a b a b * L W x y x y = norm2 (L W x b a y) ∧ L W a b x y = 0) := by
  apply scalar_split _ _ _ _ _ (L W x y a y) _ (gram hw ht he a b y)
  intro t
  rw [← centered_gram hw ht he hc hx y t,adj hw.1]
  simp only [add0,add2,scale0,scale2]
  ring

end Compress
end OpenQuantumProblem15

end

/- OQP15.RankExtend -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Compress
open PurityContact

variable {n m : ℕ} {W : State n m} {a x : Fin n → ℂ} {b : Fin m → ℂ}

theorem extend_gram (hw : IsProductPositive W) (ht : W.trace = 1)
    (he : (W*W).trace.re = 1) (hc : L W a b a b ≠ 0) (hx : L W a b x b = 0)
    (y : Fin m → ℂ) (t : ℂ) :
    (L W x b a y = 0 → L W a b a b * L W (x+t • a) y (x+t • a) y =
      norm2 (L W a b (x+t • a) y)) ∧
    (L W a b x y = 0 → L W a b a b * L W (x+t • a) y (x+t • a) y =
      norm2 (L W (x+t • a) b a y)) := by
  by_cases hz : t = 0
  · rw [hz,zero_smul,add_zero]
    rcases centered_split hw ht he hc hx y with ⟨eq,h⟩|⟨eq,h⟩
    · exact ⟨fun _ => eq, fun hu => by rw [eq,hu,h]⟩
    · exact ⟨fun hu => by rw [eq,hu,h],fun _ => eq⟩
  have hn := mul_ne_zero (star_ne_zero.mpr hz) hz
  have hf := centered_gram hw ht he hc hx y t
  constructor
  · intro hb
    apply mul_left_cancel₀ hn
    rw [add2 W a b,scale2]
    rw [hb] at hf
    simp only [norm2,star_add,star_mul,star_star,star_zero] at hf ⊢
    linear_combination hf
  · intro ha
    apply mul_left_cancel₀ hn
    rw [add0 W x b,scale0]
    rw [ha] at hf
    simp only [norm2,star_add,star_mul,star_star,star_zero] at hf ⊢
    linear_combination hf

theorem dichotomy (hw : IsProductPositive W) (ht : W.trace = 1)
    (he : (W*W).trace.re = 1) (hc : L W a b a b ≠ 0) :
    (∀ x y, L W a b a b * L W x y x y = norm2 (L W a b x y)) ∨
    (∀ x y, L W a b a b * L W x y x y = norm2 (L W x b a y)) := by
  let t (x) := L W a b x b / L W a b a b
  let f (x) := x + (-t x) • a
  have hf (x) : L W a b (f x) b = 0 := by
    unfold f t
    rw [add2,scale2,neg_mul,div_mul_cancel₀ _ hc,add_neg_cancel]
  have hg (x) : f x + t x • a = x := by simp [f,add_assoc]
  have ha (x z) : f (x+z) = f x + f z := by
    unfold f t
    rw [add2,add_div,neg_add,add_smul]
    abel
  have hd := uniform_choice (fun x y => L W (f x) b a y) (fun x y => L W a b (f x) y)
    (by intros; rw [ha,add0]) (by intros; rw [ha,add2]) (by intros; rw [add3])
    (by intros; rw [add3]) (fun x y => (centered_split hw ht he hc (hf x) y).imp And.right And.right)
  rcases hd with h|h
  · left
    intro x y
    simpa only [hg] using (extend_gram hw ht he hc (hf x) y (t x)).1 (h x y)
  · right
    intro x y
    simpa only [hg] using (extend_gram hw ht he hc (hf x) y (t x)).2 (h x y)

end Compress
end OpenQuantumProblem15

end

/- OQP15.RankPolar -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Compress
open PurityContact

variable {n m : ℕ}

theorem scale1 (W : State n m) (a b x y) (t : ℂ) :
    L W a (t • b) x y = star t * L W a b x y := by
  simp only [L,dotProduct,mulVec,Pi.star_apply,Pair.prod,Pi.smul_apply,smul_eq_mul,star_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem scale3 (W : State n m) (a b x y) (t : ℂ) :
    L W a b x (t • y) = t * L W a b x y := by
  simp only [L,dotProduct,mulVec,Pi.star_apply,Pair.prod,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem isolate (u v : ℂ) (h : u+v=0) (g : Complex.I*u+star Complex.I*v=0) : u=0 := by
  rw [Complex.star_def,Complex.conj_I] at g
  apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2:ℂ) ≠ 0) Complex.I_ne_zero)
  linear_combination Complex.I*h + g

def axis {r : ℕ} (i : Fin r) : Fin r → ℂ := Pi.single i 1

theorem entry (W : State n m) (i j k l) :
    L W (axis i) (axis j) (axis k) (axis l) = W (i,j) (k,l) := by
  simp [L,axis,dotProduct,Matrix.mulVec,Pair.prod,Fintype.sum_prod_type,
    Pi.single_apply,ite_mul,mul_ite,apply_ite (star : ℂ → ℂ)]

theorem determined {W : State n m} (h : ∀ x y, L W x y x y = 0) : W = 0 := by
  have hp (a x y) : L W a y x y = 0 := by
    apply isolate _ (L W x y a y)
    · simpa only [add0,add2,h a y,h x y,zero_add,add_zero,add_comm] using h (a+x) y
    · simpa only [add0,add2,scale0,scale2,h a y,h x y,mul_zero,zero_add,add_zero,add_comm] using
        h (a + Complex.I • x) y
  have hq (a b x y) : L W a b x y = 0 := by
    apply isolate _ (L W a y x b)
    · simpa only [add1,add3,hp a x b,hp a x y,zero_add,add_zero,add_comm] using hp a x (b+y)
    · simpa only [add1,add3,scale1,scale3,hp a x b,hp a x y,mul_zero,zero_add,add_zero,add_comm] using
        hp a x (b + Complex.I • y)
  ext ⟨i,j⟩ ⟨k,l⟩ : 2
  exact (entry W i j k l).symm.trans (hq _ _ _ _)

theorem transpose_L (W : State n m) (a b x y) :
    L (partialTranspose W) a b x y = L W a (star y) x (star b) := by
  simp only [L,Pair.prod,partialTranspose,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    Pi.star_apply,star_mul,star_star,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

end Compress
end OpenQuantumProblem15

end

/- OQP15.RankClassify -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Compress
open PurityContact

variable {n m : ℕ}

theorem dyad_L (z : Vec n m) (x y) :
    L (vecMulVec z (star z)) x y x y = norm2 (star (Pair.prod x y) ⬝ᵥ z) := by
  simp only [L,norm2,Matrix.mulVec,dotProduct,Pi.star_apply,vecMulVec_apply,
    star_sum,star_mul,star_star,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem recover {W : State n m} {a : Fin n → ℂ} {b : Fin m → ℂ} {c : ℂ}
    (hc : 0 ≤ c) (hn : c ≠ 0)
    (h : ∀ x y, c * L W x y x y = norm2 (L W x y a b)) : ∃ v : Vec n m, W = vecMulVec v (star v) := by
  let z := W *ᵥ Pair.prod a b
  have eq : c • W = vecMulVec z (star z) := by
    apply sub_eq_zero.mp
    apply determined
    intro x y
    have e : L (c • W - vecMulVec z (star z)) x y x y =
        c * L W x y x y - L (vecMulVec z (star z)) x y x y := by
      simp only [L,sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
    rw [e,dyad_L,h]
    exact sub_self _
  have hi := (Complex.nonneg_iff.mp hc).2
  have ee : c = (c.re:ℂ) := Complex.ext rfl hi.symm
  let r : ℂ := (Real.sqrt c.re : ℂ)⁻¹
  have er : r * star r = c⁻¹ := by
    simp only [r,star_inv₀,Complex.star_def,Complex.conj_ofReal,← sq,inv_pow,
      ← Complex.ofReal_pow,Real.sq_sqrt (Complex.nonneg_iff.mp hc).1,← ee]
  refine ⟨r • z,?_⟩
  have hw : W = c⁻¹ • vecMulVec z (star z) := by
    rw [← eq,smul_smul,inv_mul_cancel₀ hn,one_smul]
  rw [hw,← er]
  ext i j : 2
  simp only [vecMulVec_apply,Matrix.smul_apply,Pi.star_apply,Pi.smul_apply,smul_eq_mul,star_mul]
  ring

theorem classify {W : State n m} (hw : IsProductPositive W) (ht : W.trace = 1)
    (he : (W*W).trace.re = 1) : (∃ v : Vec n m, W = vecMulVec v (star v)) ∨
    ∃ v : Vec n m, partialTranspose W = vecMulVec v (star v) := by
  obtain ⟨⟨i,j⟩,hij⟩ : ∃ k, W k k ≠ 0 := by
    by_contra! h
    simp [Matrix.trace,Matrix.diag,h] at ht
  let a := axis i
  let b := axis j
  have hn : L W a b a b ≠ 0 := by rwa [show L W a b a b = _ from entry W i j i j]
  have hc : 0 ≤ L W a b a b := by
    refine Complex.nonneg_iff.mpr ⟨hw.2 a b,?_⟩
    have hi := congrArg Complex.im (adj hw.1 a b a b)
    simp only [Complex.star_def,Complex.conj_im] at hi
    linarith
  rcases dichotomy hw ht he hn with h|h
  · left
    apply recover (a:=a) (b:=b) hc hn
    intro x y
    rw [h,← adj hw.1 a b x y,norm2,norm2,star_star,mul_comm]
  · right
    apply recover (a:=a) (b:=star b) hc hn
    intro x y
    rw [transpose_L,transpose_L,star_star,h]

end Compress
end OpenQuantumProblem15

end

/- OQP15.ContactForm -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace PurityContact

variable {n m : ℕ}

theorem pt_one_sub (R : State n m) (t : ℝ) :
    partialTranspose (1 - t • R) = 1 - t • partialTranspose R := by
  ext ⟨i,j⟩ ⟨k,l⟩ : 2
  simp only [partialTranspose,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,Prod.mk.injEq]
  simp only [eq_comm (a:=l) (b:=j)]

theorem full_trace {W : State n m} (hw : W.IsHermitian) (ht : W.trace.re = 1) :
    W.trace = 1 := by
  have hh : star W.trace = W.trace := by rw [← trace_conjTranspose,hw.eq]
  have hi := congrArg Complex.im hh
  simp only [Complex.star_def,Complex.conj_im] at hi
  exact Complex.ext ht (by rw [Complex.one_im]; linarith)

theorem contact_form_pair {W R : State n m} (hb : IsProductPositive W) (ht : W.trace.re = 1)
    (hw : W = 1 - ((n:ℝ)*m-1) • R) (he : (W*W).trace.re = 1) :
    ∃ v : Vec n m, star v ⬝ᵥ v = 1 ∧
      (((n:ℝ)*m-1) • R = 1 - vecMulVec v (star v) ∨
       ((n:ℝ)*m-1) • partialTranspose R = 1 - vecMulVec v (star v)) := by
  have hu : W.trace = 1 := full_trace hb.1 ht
  rcases Compress.classify hb hu he with ⟨v,hv⟩|⟨v,hv⟩
  · refine ⟨v,?_,Or.inl (by rw [← hv,hw,sub_sub_cancel])⟩
    rwa [dotProduct_comm,← trace_vecMulVec,← hv]
  · have hh : (partialTranspose W).trace = W.trace := rfl
    refine ⟨v,?_,Or.inr ?_⟩
    · rwa [dotProduct_comm,← trace_vecMulVec,← hv,hh]
    · rw [← hv,hw,pt_one_sub,sub_sub_cancel]

theorem contact_form {W R : State n m} (hp : (R,W) ∈ closure (bad n m))
    (hw : W = 1 - ((n:ℝ)*m-1) • R) (he : (W*W).trace.re = 1) :
    ∃ v : Vec n m, star v ⬝ᵥ v = 1 ∧
      (((n:ℝ)*m-1) • R = 1 - vecMulVec v (star v) ∨
       ((n:ℝ)*m-1) • partialTranspose R = 1 - vecMulVec v (star v)) := by
  obtain ⟨_,_,hb,ht,_⟩ := limits hp
  exact contact_form_pair hb ht hw he

theorem beyond_of_face_exclusion (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hface : ∀ R W : State n m, (R,W) ∈ closure (bad n m) →
      ∀ v : Vec n m, star v ⬝ᵥ v = 1 →
      (((n:ℝ)*m-1) • R = 1 - vecMulVec v (star v) ∨
       ((n:ℝ)*m-1) • partialTranspose R = 1 - vecMulVec v (star v)) → False) :
    ∃ η : ℝ, 0 < η ∧ ∀ R : State n m, IsDensityMatrix R → IsAbsolutelyPPT R →
      (R*R).trace.re ≤ 1 / ((n:ℝ)*m-1)+η → IsAbsolutelySeparable R := by
  apply beyond_of_no_contact hn hm
  intro R W hp hw he _
  obtain ⟨v,hv,h⟩ := contact_form hp hw he
  exact hface R W hp v hv h

end PurityContact
end OpenQuantumProblem15

end

/- OQP15.SchurFace -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace PurityContact
open Compress

variable {n m : ℕ}

noncomputable def form (W : State n m) (v : Vec n m) := star v ⬝ᵥ W *ᵥ v

theorem form_real {W : State n m} (hw : W.IsHermitian) (v : Vec n m) :
    star (W *ᵥ v) ⬝ᵥ v = form W v ∧ form W v = ((form W v).re : ℂ) := by
  have ha : star (W *ᵥ v) ⬝ᵥ v = form W v := by
    rw [star_mulVec,hw.eq,← dotProduct_mulVec]
    rfl
  have hb : star (form W v) = form W v := by
    rw [← ha]
    simp only [dotProduct,star_sum,star_mul,Pi.star_apply,star_star]
    exact ha.symm
  have hi := congrArg Complex.im hb
  simp only [Complex.star_def,Complex.conj_im] at hi
  exact ⟨ha,Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)⟩

noncomputable def cut (W : State n m) (v : Vec n m) :=
  (form W v).re • W - vecMulVec (W *ᵥ v) (star (W *ᵥ v))

theorem dyad_vec (z v : Vec n m) :
    vecMulVec z (star z) *ᵥ v = (star z ⬝ᵥ v) • z := by
  ext i
  simp only [mulVec,dotProduct,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem cut_properties {W R : State n m} {v : Vec n m}
    (hw : IsProductPositive W) (hr : R.PosSemidef) (hg : (W*R).trace.re < 0)
    (hp : 0 < (form W v).re) :
    (cut W v).IsHermitian ∧ (cut W v) *ᵥ v = 0 ∧ (cut W v * R).trace.re < 0 ∧
    ∀ x y, star (W *ᵥ v) ⬝ᵥ Pair.prod x y = 0 → 0 ≤ (L (cut W v) x y x y).re := by
  refine ⟨?_,?_,?_,?_⟩
  · exact (hw.1.smul (show IsSelfAdjoint (form W v).re from star_trivial _)).sub (posSemidef_vecMulVec_self_star _).isHermitian
  · obtain ⟨ha,hb⟩ := form_real hw.1 v
    rw [cut,sub_mulVec,smul_mulVec,dyad_vec,ha,hb,Complex.ofReal_re,← Complex.coe_smul,sub_self]
  · have hh := (Complex.nonneg_iff.mp (hr.dotProduct_mulVec_nonneg (W *ᵥ v))).1
    rw [cut,Matrix.sub_mul,Matrix.smul_mul,trace_sub,trace_smul,
      trace_mul_comm (vecMulVec _ _),mul_vecMulVec,trace_vecMulVec,dotProduct_comm,
      Complex.sub_re,Complex.real_smul,Complex.re_ofReal_mul]
    exact sub_neg.mpr ((mul_neg_of_pos_of_neg hp hg).trans_le hh)
  · intro x y he
    rw [L,cut,sub_mulVec,dyad_vec,he,zero_smul,sub_zero,smul_mulVec,dotProduct_smul,
      Complex.real_smul,Complex.re_ofReal_mul]
    exact mul_nonneg hp.le (hw.2 x y)

end PurityContact
end OpenQuantumProblem15

end

/- OQP15.Tangent -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace PurityContact
open Compress
variable {n m : ℕ}

noncomputable def skew (z : Vec n m) (x : Fin n → ℂ) (b y : Fin m → ℂ) :=
  (star z ⬝ᵥ Pair.prod x b) • y - (star z ⬝ᵥ Pair.prod x y) • b

theorem skew_zero (z : Vec n m) (x b y) : star z ⬝ᵥ Pair.prod x (skew z x b y) = 0 := by
  have hh : Pair.prod x (skew z x b y) =
      (star z ⬝ᵥ Pair.prod x b) • Pair.prod x y - (star z ⬝ᵥ Pair.prod x y) • Pair.prod x b := by
    ext
    simp only [Pair.prod,skew,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [hh,dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    mul_comm,sub_self]

def tangentSet (v : Vec n m) : Set ((State n m × State n m) × State n m) :=
  {p | p.2.IsHermitian ∧ p.2 *ᵥ v = 0 ∧ (p.2 * p.1.1).trace.re ≤ 0 ∧
    (∃ i j, ‖p.2 i j‖ = 1) ∧ ∀ x b y,
      0 ≤ (form p.2 (Pair.prod x (skew (p.1.2 *ᵥ v) x b y))).re}

theorem continuous_vec {α : Type*} [TopologicalSpace α]
    {W : α → State n m} {u : α → Vec n m} (hw : Continuous W) (hu : Continuous u) :
    Continuous (fun t => W t *ᵥ u t) := by
  apply continuous_pi
  intro i
  exact continuous_finsetSum _ fun j _ =>
    (hw.matrix_elem i j).mul ((continuous_apply j).comp hu)

theorem continuous_dot {α : Type*} [TopologicalSpace α]
    {u w : α → Vec n m} (hu : Continuous u) (hw : Continuous w) :
    Continuous (fun t => star (u t) ⬝ᵥ w t) :=
  continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp hu).star.mul ((continuous_apply i).comp hw)

theorem closed_tangent (v : Vec n m) : IsClosed (tangentSet v) := by
  let T := (State n m × State n m) × State n m
  have hc : Continuous (fun p : T => p.2) := continuous_snd
  have hd : Continuous (fun p : T => p.1.1) := continuous_fst.comp continuous_fst
  have h1 : IsClosed {p : T | p.2 *ᵥ v = 0} :=
    isClosed_eq (continuous_vec hc (continuous_const (y:=v))) continuous_const
  have h2 : IsClosed {p : T | (p.2 * p.1.1).trace.re ≤ 0} :=
    isClosed_le (Complex.continuous_re.comp (cont_trace.comp (hc.mul hd))) continuous_const
  have h3 : IsClosed {p : T | ∃ i j, ‖p.2 i j‖ = 1} := by
    simp only [Set.ofPred_exists]
    exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
      isClosed_eq (hc.matrix_elem i j).norm continuous_const
  suffices h4 : IsClosed {p : T | ∀ x b y,
      0 ≤ (form p.2 (Pair.prod x (skew (p.1.2 *ᵥ v) x b y))).re} from
    (closed_herm.preimage hc).inter (h1.inter (h2.inter (h3.inter h4)))
  refine closed_all fun x => closed_all fun b => closed_all fun y => ?_
  have hz : Continuous (fun p : T => p.1.2 *ᵥ v) :=
    continuous_vec (continuous_snd.comp continuous_fst) continuous_const
  have hs : Continuous (fun p : T => skew (p.1.2 *ᵥ v) x b y) :=
    ((continuous_dot hz continuous_const).smul continuous_const).sub
      ((continuous_dot hz continuous_const).smul continuous_const)
  have ha : Continuous (fun p : T => Pair.prod x (skew (p.1.2 *ᵥ v) x b y)) :=
    continuous_pi fun i => continuous_const.mul ((continuous_apply i.2).comp hs)
  exact isClosed_le continuous_const (Complex.continuous_re.comp
    (continuous_dot ha (continuous_vec hc ha)))

end PurityContact
end OpenQuantumProblem15

end

/- OQP15.TangentNorm -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace PurityContact

variable {n m : ℕ}

theorem normalize_entry {H : State n m} (hn : H ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ t • H ∈ box n m ∧ ∃ i j, ‖(t • H) i j‖ = 1 := by
  obtain ⟨i,j,hij⟩ : ∃ i j, H i j ≠ 0 := by
    by_contra! h
    exact hn (Matrix.ext fun i j => h i j)
  let f (p : (Fin n × Fin m) × (Fin n × Fin m)) := ‖H p.1 p.2‖
  obtain ⟨⟨a,b⟩,_,h⟩ := Finset.exists_max_image Finset.univ f
    ⟨(i,j),Finset.mem_univ _⟩
  have hp : 0 < ‖H a b‖ := (norm_pos_iff.mpr hij).trans_le (h _ (Finset.mem_univ (i,j)))
  refine ⟨‖H a b‖⁻¹, inv_pos.mpr hp,?_,a,b,?_⟩
  · intro k _ l _
    rw [Metric.mem_closedBall,dist_zero_right,Matrix.smul_apply,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
    exact (inv_mul_le_iff₀ hp).mpr (by rw [mul_one]; exact h (k,l) (Finset.mem_univ _))
  · rw [Matrix.smul_apply,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
      inv_mul_cancel₀ hp.ne']

theorem tangent_exists {W R : State n m} {v : Vec n m}
    (hw : IsProductPositive W) (hr : R.PosSemidef) (hg : (W*R).trace.re < 0)
    (hp : 0 < (form W v).re) :
    ∃ H ∈ box n m, ((R,W),H) ∈ tangentSet v := by
  obtain ⟨hh,hz,hn,hp'⟩ := cut_properties hw hr hg hp
  obtain ⟨t,ht,hb,hs⟩ := normalize_entry (H:=cut W v) (by
    intro he
    simp [he] at hn)
  refine ⟨_,hb,hh.smul (show IsSelfAdjoint t from star_trivial _),?_,?_,hs,?_⟩
  · rw [smul_mulVec,hz,smul_zero]
  · rw [Matrix.smul_mul,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
    exact (mul_neg_of_pos_of_neg ht hn).le
  · intro x b y
    rw [form,smul_mulVec,dotProduct_smul,Complex.real_smul,Complex.re_ofReal_mul]
    exact mul_nonneg ht.le (hp' _ _ (skew_zero _ _ _ _))

end PurityContact
end OpenQuantumProblem15

end

/- OQP15.TangentLimit -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace PurityContact

variable {n m : ℕ}

def detected (n m : ℕ) : Set (State n m × State n m) :=
  {p | IsDensityMatrix p.1 ∧ IsProductPositive p.2 ∧
    p.2.trace.re = 1 ∧ (p.2*p.1).trace.re < 0}

theorem tangent_limit {R W : State n m}
    (hp : (R,W) ∈ closure (detected n m)) {v : Vec n m}
    (hv : 0 < (form W v).re) : ∃ H, ((R,W),H) ∈ tangentSet v := by
  let S := (box n m ×ˢ box n m) ×ˢ box n m
  have hc : IsCompact S := (compact_box.prod compact_box).prod compact_box
  let U := {p : State n m × State n m | 0 < (form p.2 v).re}
  have ho : IsOpen U := isOpen_lt continuous_const
    (Complex.continuous_re.comp ((cont_form v).comp continuous_snd))
  have hi : (R,W) ∈ closure (U ∩ detected n m) :=
    ho.inter_closure (show (R,W) ∈ U ∩ closure (detected n m) from ⟨hv,hp⟩)
  have he : closure (U ∩ detected n m) ⊆ Prod.fst '' (S ∩ tangentSet v) := by
    refine closure_minimal ?_ ((hc.inter_right (closed_tangent v)).image continuous_fst).isClosed
    rintro ⟨A,B⟩ ⟨hu,ha,hb,ht,hg⟩
    obtain ⟨H,hh,hh'⟩ := tangent_exists hb ha.1 hg (v:=v) hu
    exact ⟨((A,B),H),⟨⟨⟨density_box ha,bp_box hb ht⟩,hh⟩,hh'⟩,rfl⟩
  obtain ⟨⟨p,H⟩,⟨_,hh⟩,heq⟩ := he hi
  change p = (R,W) at heq
  subst p
  exact ⟨H,hh⟩

end PurityContact
end OpenQuantumProblem15

end

/- OQP15.TangentPT -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace PurityContact

variable {n m : ℕ}

theorem pt_trace_pair (W R : State n m) :
    (partialTranspose W * partialTranspose R).trace = (W*R).trace := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,partialTranspose,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]

theorem pt_detected {R W : State n m} (hp : (R,W) ∈ closure (bad n m)) :
    (partialTranspose R,partialTranspose W) ∈ closure (detected n m) := by
  let f (p : State n m × State n m) := (partialTranspose p.1,partialTranspose p.2)
  have hc : Continuous f :=
    (cont_pt.comp continuous_fst).prodMk (cont_pt.comp continuous_snd)
  refine (show closure (bad n m) ⊆ f ⁻¹' closure (detected n m) from ?_) hp
  refine closure_minimal ?_ (isClosed_closure.preimage hc)
  rintro ⟨A,B⟩ ⟨ha,hp',hb,ht,hg⟩
  apply subset_closure
  have hpa : IsPPT A := by simpa using hp' 1 (Submonoid.one_mem _)
  have hh : IsProductPositive (partialTranspose B) := by
    refine ⟨?_,fun a b => ?_⟩
    · ext i j : 2
      exact hb.1.apply (i.1,j.2) (j.1,i.2)
    · change 0 ≤ (Compress.L (partialTranspose B) a b a b).re
      rw [Compress.transpose_L]
      exact hb.2 _ _
  refine ⟨⟨hpa,ha.2⟩,hh,ht,?_⟩
  change (partialTranspose B * partialTranspose A).trace.re < 0
  rwa [pt_trace_pair]

end PurityContact
end OpenQuantumProblem15

end

/- OQP15.TangentReduction -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace PurityContact

variable {n m : ℕ}

def FaceSupport (v : Vec n m) (H : State n m) :=
  H.IsHermitian ∧ H *ᵥ v = 0 ∧ H.trace.re ≤ 0 ∧ H ≠ 0 ∧
  ∀ x b y, 0 ≤ (form H (Pair.prod x (skew v x b y))).re

theorem face_support {R : State n m} {v : Vec n m}
    (hp : (R,vecMulVec v (star v)) ∈ closure (detected n m))
    (hv : star v ⬝ᵥ v = 1) {t : ℝ} (ht : 0 ≤ t)
    (he : t • R = 1 - vecMulVec v (star v)) : ∃ H, FaceSupport v H := by
  have hh : vecMulVec v (star v) *ᵥ v = v := by rw [dyad_vec,hv,one_smul]
  obtain ⟨H,hs,hz,hg,⟨i,j,hij⟩,hf⟩ := tangent_limit hp (v:=v) (by
    rw [form,hh,hv,Complex.one_re]
    exact one_pos)
  change H *ᵥ v = 0 at hz
  change (H * R).trace.re ≤ 0 at hg
  refine ⟨H,hs,hz,?_,?_,?_⟩
  · have eq : H * (t • R) = H := by
      rw [he,Matrix.mul_sub,Matrix.mul_one,mul_vecMulVec,hz]
      simp
    have hg' := mul_nonpos_of_nonneg_of_nonpos ht hg
    rw [← Complex.re_ofReal_mul,← Complex.real_smul,← trace_smul,
      ← Matrix.mul_smul,eq] at hg'
    exact hg'
  · intro hn
    change ‖H i j‖ = 1 at hij
    simp [hn] at hij
  · intro x b y
    simpa only [hh] using hf x b y

theorem tangent_reduction (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hx : ∀ R W : State n m, (R,W) ∈ closure (bad n m) →
      W = 1 - ((n:ℝ)*m-1) • R → ∀ v : Vec n m, star v ⬝ᵥ v = 1 →
      (W = vecMulVec v (star v) ∨ partialTranspose W = vecMulVec v (star v)) →
      ∀ H, FaceSupport v H → False) :
    ∃ η : ℝ, 0 < η ∧ ∀ R : State n m, IsDensityMatrix R → IsAbsolutelyPPT R →
      (R*R).trace.re ≤ 1 / ((n:ℝ)*m-1)+η → IsAbsolutelySeparable R := by
  apply beyond_of_no_contact hn hm
  intro R W hp hw he _
  have ht : 0 ≤ (n:ℝ)*m-1 := by
    have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
    have hm' : 2 ≤ (m:ℝ) := by exact_mod_cast hm
    nlinarith
  obtain ⟨v,hv,hs⟩ := contact_form hp hw he
  rcases hs with hs|hs
  · have hW : W = vecMulVec v (star v) := by rw [hw,hs,sub_sub_cancel]
    have hsub : bad n m ⊆ detected n m := by
      intro p h
      exact ⟨h.1,h.2.2⟩
    have hd : (R,W) ∈ closure (detected n m) := closure_mono hsub hp
    rw [hW] at hd
    obtain ⟨H,h⟩ := face_support hd hv ht hs
    exact hx R W hp hw v hv (Or.inl hW) H h
  · have hW : partialTranspose W = vecMulVec v (star v) := by
      rw [hw,pt_one_sub,hs,sub_sub_cancel]
    have hd := pt_detected hp
    rw [hW] at hd
    obtain ⟨H,h⟩ := face_support hd hv ht hs
    exact hx R W hp hw v hv (Or.inr hW) H h

end PurityContact
end OpenQuantumProblem15

end
