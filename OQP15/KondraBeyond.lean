module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.KondraLifting

@[expose] public section

/- OQP15.KondraChain -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Kondra
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress
variable {n m : ℕ} {R A H : State n m} {c : ℝ} {S : Finset (Vec n m)} {v w : Vec n m}

open Filter Topology
variable {T : Finset (Vec n m)} {B : State n m}

structure Step (S T : Finset (Vec n m)) (B H : State n m) : Prop where
  pos : B.PosSemidef
  herm : H.IsHermitian
  neg : (H*B).trace.re < 0
  kill : ∀ u ∈ S, H *ᵥ u = 0
  test : ∀ x y, Free T x y → 0 ≤ (form H (Pair.prod x y)).re

theorem Step.rescale (hs : Step S T B H) {t : ℝ} (ht : 0 < t) :
    Step S T B (t • H) := by
  refine ⟨hs.pos,hs.herm.smul (show IsSelfAdjoint t from star_trivial _),?_,?_,?_⟩
  · rw [Matrix.smul_mul,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
    exact mul_neg_of_pos_of_neg ht hs.neg
  · intro u hu
    rw [smul_mulVec,hs.kill u hu,smul_zero]
  · intro x y he
    rw [form,smul_mulVec,dotProduct_smul,Complex.real_smul,Complex.re_ofReal_mul]
    exact mul_nonneg ht.le (hs.test x y he)

theorem Step.eliminate (hs : Step S T B H) (hv : 0 < (form H v).re) :
    Step (insert v S) (insert (H *ᵥ v) T) B (cut H v) := by
  refine ⟨hs.pos,(hs.herm.smul (show IsSelfAdjoint (form H v).re from star_trivial _)).sub
    (posSemidef_vecMulVec_self_star _).isHermitian,?_,?_,?_⟩
  · have hh := (Complex.nonneg_iff.mp (hs.pos.dotProduct_mulVec_nonneg (H *ᵥ v))).1
    rw [cut,Matrix.sub_mul,Matrix.smul_mul,trace_sub,trace_smul,
      trace_mul_comm (vecMulVec _ _),mul_vecMulVec,trace_vecMulVec,dotProduct_comm,
      Complex.sub_re,Complex.real_smul,Complex.re_ofReal_mul]
    exact sub_neg.mpr ((mul_neg_of_pos_of_neg hv hs.neg).trans_le hh)
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl|hu'
    · obtain ⟨ha,hb⟩ := form_real hs.herm u
      rw [cut,sub_mulVec,smul_mulVec,dyad_vec,ha,hb,Complex.ofReal_re,← Complex.coe_smul,sub_self]
    rw [cut,sub_mulVec,smul_mulVec,dyad_vec,← move_dot hs.herm,hs.kill _ hu',
      dotProduct_zero,zero_smul,smul_zero,sub_zero]
  · intro x y he
    have hh : star (H *ᵥ v) ⬝ᵥ Pair.prod x y = 0 := he _ (Finset.mem_insert_self _ _)
    rw [form,cut,sub_mulVec,dyad_vec,hh,zero_smul,sub_zero,smul_mulVec,dotProduct_smul,
      Complex.real_smul,Complex.re_ofReal_mul]
    exact mul_nonneg hv.le (hs.test x y (fun z hz => he z (Finset.mem_insert_of_mem hz)))

def Liftable (S : Finset (Vec n m)) (T : ℕ → Finset (Vec n m)) :=
  ∀ (x : Fin n → ℂ) y, Free S x y → ∃ f : ℕ → Fin m → ℂ,
    Tendsto f atTop (𝓝 y) ∧ ∀ k, Free (T k) x (f k)

def Chain (R : State n m) (S : Finset (Vec n m)) : Prop :=
  ∃ (T : ℕ → Finset (Vec n m)) (B H : ℕ → State n m),
    Tendsto B atTop (𝓝 (partialTranspose R)) ∧ (∀ k, Step S (T k) (B k) (H k)) ∧ Liftable S T

theorem Liftable.comp {T : ℕ → Finset (Vec n m)} (h : Liftable S T)
    {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) : Liftable S (T ∘ f) := by
  intro x y hy
  obtain ⟨g,hg,hb⟩ := h x y hy
  exact ⟨g ∘ f,hg.comp hf,fun k => hb (f k)⟩

end Kondra

end OpenQuantumProblem15

end

/- OQP15.KondraSelection -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Kondra
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress
variable {n m : ℕ} {R A H : State n m} {c : ℝ} {S : Finset (Vec n m)} {v w : Vec n m}

open Filter Topology
variable {T : ℕ → Finset (Vec n m)} {B W : ℕ → State n m}

theorem limit_allowed (ht : Liftable S T) (hs : ∀ i, Step S (T i) (B i) (W i))
    (hw : Tendsto W atTop (𝓝 H)) : Allowed S H := by
  refine ⟨closed_herm.mem_of_tendsto hw (Eventually.of_forall fun i => (hs i).herm),?_,?_⟩
  · intro u hu
    have hc : IsClosed {X : State n m | X *ᵥ u = 0} :=
      isClosed_eq (continuous_vec continuous_id continuous_const) continuous_const
    exact hc.mem_of_tendsto hw (Eventually.of_forall fun i => (hs i).kill u hu)
  · intro x y hy
    obtain ⟨f,hf,hg⟩ := ht x y hy
    have hc : Continuous (fun p : State n m × (Fin m → ℂ) => Pair.prod x p.2) :=
      continuous_pi fun i => continuous_const.mul ((continuous_apply i.2).comp continuous_snd)
    have hd := Complex.continuous_re.comp (continuous_dot hc (continuous_vec continuous_fst hc))
    exact ge_of_tendsto (hd.continuousAt.tendsto.comp (hw.prodMk_nhds hf))
      (Eventually.of_forall fun i => (hs i).test x (f i) (hg i))

theorem Chain.select (h : Chain R S) :
    ∃ (T : ℕ → Finset (Vec n m)) (B W : ℕ → State n m) (H : State n m),
      Tendsto B atTop (𝓝 (partialTranspose R)) ∧ (∀ k, Step S (T k) (B k) (W k)) ∧
      Liftable S T ∧ Tendsto W atTop (𝓝 H) ∧ H ≠ 0 ∧ Allowed S H ∧
      (H*partialTranspose R).trace.re ≤ 0 := by
  obtain ⟨T,B,W,hb,hs,ht⟩ := h
  have hn (i) : W i ≠ 0 := by
    intro he
    have hh := (hs i).neg
    simp [he] at hh
  choose t hp hbox he using fun i => normalize_entry (hn i)
  let X i := t i • W i
  let : FirstCountableTopology (State n m) :=
    inferInstanceAs (FirstCountableTopology (Fin n × Fin m → Fin n × Fin m → ℂ))
  obtain ⟨H,_,f,hf,hl⟩ := compact_box.tendsto_subseq (show ∀ i, X i ∈ box n m from hbox)
  have hB := hb.comp hf.tendsto_atTop
  have hT := ht.comp hf.tendsto_atTop
  have hS (k) : Step S ((T ∘ f) k) ((B ∘ f) k) ((X ∘ f) k) :=
    (hs _).rescale (hp _)
  refine ⟨_,_,_,H,hB,hS,hT,hl,?_,limit_allowed hT hS hl,?_⟩
  · have hc : IsClosed {Y : State n m | ∃ i j, ‖Y i j‖ = 1} := by
      simp only [Set.ofPred_exists]
      exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
        isClosed_eq (continuous_id.matrix_elem i j).norm continuous_const
    obtain ⟨i,j,hij⟩ := hc.mem_of_tendsto hl (Eventually.of_forall fun k => he (f k))
    intro hz
    change ‖H i j‖ = 1 at hij
    simp [hz] at hij
  · have hc := Complex.continuous_re.comp (cont_trace (n:=n) (m:=m))
    exact le_of_tendsto (hc.continuousAt.tendsto.comp (hl.mul hB))
      (Eventually.of_forall fun k => (hS k).neg.le)

end Kondra

end OpenQuantumProblem15

end

/- OQP15.KondraCorrection -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Kondra
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress
variable {n m : ℕ} {R A H : State n m} {c : ℝ} {S : Finset (Vec n m)} {v w : Vec n m}

open Filter Topology

theorem free_correct {T : Finset (Vec n m)} (x : Fin n → ℂ) (b y : Fin m → ℂ)
    (hb : Free T x b) (hy : Free T x y) (u : Vec n m) (z : ℂ) :
    Free (insert u T) x (z • skew u x b y) := by
  intro w hw
  rw [← contract_dot,dotProduct_smul]
  suffices hh : star (contract w x) ⬝ᵥ skew u x b y = 0 by rw [hh,smul_zero]
  rcases Finset.mem_insert.mp hw with rfl|hw'
  · rw [contract_dot]
    exact skew_zero w x b y
  rw [skew,dotProduct_sub,dotProduct_smul,dotProduct_smul,contract_dot,contract_dot,
    hy _ hw',hb _ hw',smul_zero,smul_zero,sub_zero]

theorem Model.correct (h : Model R A c) (hs : Family R (insert v S)) (hv : v ∉ S)
    {T : ℕ → Finset (Vec n m)} (ht : Liftable S T)
    {W : ℕ → State n m} (hw : Tendsto W atTop (𝓝 H))
    {t : ℝ} (hp : 0 < t) (he : H *ᵥ v = (t:ℂ) • v) :
    Liftable (insert v S) (fun k => insert (W k *ᵥ v) (T k)) := by
  intro x y hy
  by_cases hx : x = 0
  · subst x
    exact ⟨fun _ => y,tendsto_const_nhds,fun _ _ _ => by simp [phi,Pair.prod,dotProduct]⟩
  obtain ⟨b,hb,hne⟩ := h.free_pivot hs hv hx
  obtain ⟨g,hg,hg'⟩ := ht x b hb
  obtain ⟨f,hf,hf'⟩ := ht x y (fun u hu => hy u (Finset.mem_insert_of_mem hu))
  let z := (star (t:ℂ) * phi v x b)⁻¹
  refine ⟨fun k => z • skew (W k *ᵥ v) x (g k) (f k),?_,
    fun k => free_correct x _ _ (hg' k) (hf' k) _ _⟩
  let F (p : State n m × (Fin m → ℂ) × (Fin m → ℂ)) :=
    z • skew (p.1 *ᵥ v) x p.2.1 p.2.2
  have hc : Continuous F := by
    have hu : Continuous (fun p : State n m × (Fin m → ℂ) × (Fin m → ℂ) => p.1 *ᵥ v) :=
      continuous_vec continuous_fst continuous_const
    have hb' : Continuous (fun p : State n m × (Fin m → ℂ) × (Fin m → ℂ) =>
        Pair.prod x p.2.1) :=
      continuous_pi fun i => continuous_const.mul ((continuous_apply i.2).comp continuous_snd.fst)
    have hy' : Continuous (fun p : State n m × (Fin m → ℂ) × (Fin m → ℂ) =>
        Pair.prod x p.2.2) :=
      continuous_pi fun i => continuous_const.mul ((continuous_apply i.2).comp continuous_snd.snd)
    exact (continuous_const (y:=z)).smul (((continuous_dot hu hb').smul continuous_snd.snd).sub
      ((continuous_dot hu hy').smul continuous_snd.fst))
  have hz : F (H,b,y) = y := by
    change z • skew (H *ᵥ v) x b y = y
    have hh : star v ⬝ᵥ Pair.prod x y = 0 := hy _ (Finset.mem_insert_self _ _)
    rw [he,skew,star_smul,smul_dotProduct,smul_dotProduct,hh,smul_zero,zero_smul,
      sub_zero,smul_eq_mul,smul_smul]
    exact (by rw [inv_mul_cancel₀ (mul_ne_zero
      (star_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hp.ne')) hne),one_smul] :
      ((star (t:ℂ) * phi v x b)⁻¹ * (star (t:ℂ) * phi v x b)) • y = y)
  have hl := hc.continuousAt.tendsto.comp (hw.prodMk_nhds (hg.prodMk_nhds hf))
  rw [hz] at hl
  exact hl

end Kondra

end OpenQuantumProblem15

end

/- OQP15.KondraDescent -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Kondra
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress
variable {n m : ℕ} {R A H : State n m} {c : ℝ} {S : Finset (Vec n m)} {v w : Vec n m}

open Filter Topology

theorem Model.advance (h : Model R A c) (hs : Family R S) (hc : Chain R S) :
    ∃ v, v ∉ S ∧ Family R (insert v S) ∧ Chain R (insert v S) := by
  obtain ⟨T,B,W,H,hb,hs',ht,hw,hn,ha,hg⟩ := hc.select
  obtain ⟨v,hv,hu,t,hp,he⟩ := h.pivot hs ha hg hn
  have hh : 0 < (form H v).re := by
    rw [form,he,dotProduct_smul,hu.unit _ (Finset.mem_insert_self _ _),
      smul_eq_mul,mul_one,Complex.ofReal_re]
    exact hp
  have hlim := (Complex.continuous_re.comp (cont_form v)).continuousAt.tendsto.comp hw
  obtain ⟨k,hk⟩ := eventually_atTop.1 (hlim.eventually (lt_mem_nhds hh))
  let f (i : ℕ) := i+k
  have hf : Tendsto f atTop atTop := tendsto_atTop_mono (fun i => Nat.le_add_right i k)
    tendsto_id
  have hz := h.correct hu hv ht hw hp he
  refine ⟨v,hv,hu,_,B ∘ f,fun i => cut (W (f i)) v,hb.comp hf,?_,hz.comp hf⟩
  intro i
  exact (hs' (f i)).eliminate (hk (f i) (Nat.le_add_left k i))

theorem start_chain (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hp : R ∈ closure (pptBad n m)) : Chain R ∅ := by
  let : FirstCountableTopology (State n m) :=
    inferInstanceAs (FirstCountableTopology (Fin n × Fin m → Fin n × Fin m → ℂ))
  obtain ⟨B,hb,hl⟩ := mem_closure_iff_seq_limit.mp hp
  have he (k) : ∃ W, Step (∅ : Finset (Vec n m)) ∅ (partialTranspose (B k)) W := by
    obtain ⟨hr,ht,hs⟩ := hb k
    obtain ⟨W,hw,_,hg⟩ := separate (by omega : 0 < n) (by omega : 0 < m) hr hs
    exact ⟨partialTranspose W,ht,(flip_bp hw).1,by rwa [pt_trace_pair],by simp,
      fun x y _ => (flip_bp hw).2 x y⟩
  choose W hw using he
  exact ⟨fun _ => ∅,partialTranspose ∘ B,W,cont_pt.continuousAt.tendsto.comp hl,hw,
    fun _ y _ => ⟨fun _ => y,tendsto_const_nhds,fun _ _ h => (Finset.notMem_empty _ h).elim⟩⟩

theorem Model.exclude (h : Model R A c) (hp : R ∈ closure (pptBad n m)) : False := by
  have he (k : ℕ) : ∃ S : Finset (Vec n m), Family R S ∧ Chain R S ∧ S.card = k := by
    induction k with
    | zero => exact ⟨∅,⟨by simp,by simp,by simp⟩,start_chain h.hn h.hm hp,rfl⟩
    | succ k ih =>
      obtain ⟨S,hs,hc,hk⟩ := ih
      obtain ⟨v,hv,hu,he⟩ := h.advance hs hc
      exact ⟨_,hu,he,by rw [Finset.card_insert_of_notMem hv,hk]⟩
  obtain ⟨S,hs,_,hk⟩ := he (n*m+1)
  have hb := hs.size
  rw [hk] at hb
  exact Nat.not_succ_le_self _ hb

end Kondra

end OpenQuantumProblem15

end

/- OQP15.KondraBeyond -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

open PurityContact Kondra

theorem spectral_ratio_beyond_kondra (N M : ℕ) (hN : 2 ≤ N) (hNM : N ≤ M) :
    ∃ η' : ℝ, 0 < η' ∧ ∀ (ρ : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ),
      IsDensityMatrix ρ → IsPPT ρ →
      (∃ a b : ℝ, 0 < b ∧ a / b ≤ ((N : ℝ) + 1) / ((N : ℝ) - 1) + η' ∧
        (∀ v : Fin N × Fin M → ℂ, (star v ⬝ᵥ v) = 1 →
          b ≤ (star v ⬝ᵥ ρ.mulVec v).re ∧ (star v ⬝ᵥ ρ.mulVec v).re ≤ a)) →
      IsSeparable ρ := by
  apply ratio_gain
  intro R hp hr ht hx
  have hm : 2 ≤ M := hN.trans hNM
  have hd := (purity_bound hr (t:=((N:ℝ)+1)/(N-1)) hx).1
  obtain ⟨c,hc,h⟩ := centered hN hr hx
  have hh : (((N:ℝ):ℂ) • (1 : State N M) - (c:ℂ) • R).IsHermitian := by
    rw [IsHermitian,conjTranspose_sub,conjTranspose_smul,conjTranspose_smul,
      conjTranspose_one,hr.1.isHermitian.eq]
    simp
  exact Model.exclude (R:=R) (c:=c) (A:=((N:ℝ):ℂ) • (1 : State N M) - (c:ℂ) • R)
    ⟨hN,hm,hc,hr,hd,ht,h,hh,rfl⟩ hp

end OpenQuantumProblem15

end
