module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.PurityContact

@[expose] public section

/- OQP15.ContactCompact -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace PurityContact

variable {n m : ℕ}

noncomputable def box (n m : ℕ) : Set (State n m) :=
  Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall (0:ℂ) 1

theorem compact_box : IsCompact (box n m) :=
  isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _

theorem bp_box {W : State n m} (hw : IsProductPositive W) (ht : W.trace.re = 1) :
    W ∈ box n m := by
  intro i _ j _
  rw [Metric.mem_closedBall,dist_zero_right]
  have hb := bp_frobenius_sq_le_trace_sq W hw
  rw [Bridge.re_trace_mul_self hw.1,ht,one_pow] at hb
  have hi := Finset.single_le_sum (s := Finset.univ) (f := fun a => ∑ b, ‖W a b‖^2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hj := Finset.single_le_sum (s := Finset.univ) (f := fun b => ‖W i b‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  nlinarith [hj.trans (hi.trans hb)]

theorem density_box {R : State n m} (hr : IsDensityMatrix R) : R ∈ box n m := by
  apply bp_box ⟨hr.1.isHermitian,?_⟩ (by rw [hr.2,Complex.one_re])
  intro a b
  exact (Complex.nonneg_iff.mp (hr.1.dotProduct_mulVec_nonneg _)).1

theorem cont_form (v : Fin n × Fin m → ℂ) :
    Continuous (fun R : State n m => star v ⬝ᵥ R.mulVec v) := by
  simp only [mulVec,dotProduct]
  refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
  exact continuous_finsetSum _ fun j _ =>
    ((continuous_id : Continuous (id : State n m → _)).matrix_elem i j).mul continuous_const

theorem closed_herm : IsClosed {W : State n m | W.IsHermitian} := by
  have hc : Continuous (fun R : State n m => Rᴴ) :=
    continuous_matrix fun i j =>
      ((continuous_id : Continuous (id : State n m → _)).matrix_elem j i).star
  exact isClosed_eq hc continuous_id

theorem closed_all {α : Type*} {β : Sort*} [TopologicalSpace α] {p : α → β → Prop}
    (h : ∀ b, IsClosed {x | p x b}) : IsClosed {x | ∀ b, p x b} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

theorem closed_bp : IsClosed {W : State n m | IsProductPositive W} := by
  have h : IsClosed {W : State n m | ∀ (a : Fin n → ℂ) (b : Fin m → ℂ),
      0 ≤ (star (fun p : Fin n × Fin m => a p.1 * b p.2) ⬝ᵥ
          W.mulVec (fun p => a p.1 * b p.2)).re} :=
    closed_all fun a => closed_all fun b =>
      isClosed_le continuous_const (Complex.continuous_re.comp (cont_form _))
  exact closed_herm.inter h

theorem cont_pt : Continuous (partialTranspose : State n m → State n m) :=
  continuous_matrix fun i j => continuous_id.matrix_elem (i.1,j.2) (j.1,i.2)

theorem cont_trace : Continuous (Matrix.trace : State n m → ℂ) :=
  continuous_finsetSum _ fun i _ => continuous_id.matrix_elem i i

theorem closed_psd : IsClosed {R : State n m | R.PosSemidef} := by
  simp only [posSemidef_iff_dotProduct_mulVec]
  have h : IsClosed {R : State n m | ∀ v, 0 ≤ star v ⬝ᵥ R.mulVec v} := by
    simp only [Complex.nonneg_iff]
    refine closed_all fun v => ?_
    exact (isClosed_le continuous_const (Complex.continuous_re.comp (cont_form v))).inter
      (isClosed_eq continuous_const (Complex.continuous_im.comp (cont_form v)))
  exact closed_herm.inter h

theorem closed_density : IsClosed {R : State n m | IsDensityMatrix R} :=
  closed_psd.inter (isClosed_eq cont_trace continuous_const)

theorem closed_appt : IsClosed {R : State n m | IsAbsolutelyPPT R} := by
  unfold IsAbsolutelyPPT
  refine closed_all fun U => ?_
  by_cases hu : U ∈ Matrix.unitaryGroup _ ℂ
  · simp only [hu,true_implies]
    have hc : Continuous (fun X : State n m => U * X * star U) :=
      (continuous_const.mul continuous_id).mul continuous_const
    exact closed_psd.preimage (cont_pt.comp hc)
  · simp [hu]

def bad (n m : ℕ) : Set (State n m × State n m) :=
  {p | IsDensityMatrix p.1 ∧ IsAbsolutelyPPT p.1 ∧ IsProductPositive p.2 ∧
    p.2.trace.re = 1 ∧ (p.2*p.1).trace.re < 0}

theorem compact_bad : IsCompact (closure (bad n m)) := by
  apply (compact_box.prod compact_box).of_isClosed_subset isClosed_closure
  apply closure_minimal _ (compact_box.prod compact_box).isClosed
  exact fun _ h => ⟨density_box h.1,bp_box h.2.2.1 h.2.2.2.1⟩

theorem limits {p : State n m × State n m} (hp : p ∈ closure (bad n m)) :
    IsDensityMatrix p.1 ∧ IsAbsolutelyPPT p.1 ∧ IsProductPositive p.2 ∧
    p.2.trace.re = 1 ∧ (p.2*p.1).trace.re ≤ 0 := by
  have h : IsClosed {q : State n m × State n m | IsDensityMatrix q.1 ∧
      IsAbsolutelyPPT q.1 ∧ IsProductPositive q.2 ∧ q.2.trace.re = 1 ∧
      (q.2*q.1).trace.re ≤ 0} :=
    (closed_density.preimage continuous_fst).inter ((closed_appt.preimage continuous_fst).inter
      ((closed_bp.preimage continuous_snd).inter
        ((isClosed_eq (Complex.continuous_re.comp (cont_trace.comp continuous_snd))
          continuous_const).inter (isClosed_le (Complex.continuous_re.comp
            (cont_trace.comp (continuous_snd.mul continuous_fst))) continuous_const))))
  refine closure_minimal ?_ h hp
  intro q e
  exact ⟨e.1,e.2.1,e.2.2.1,e.2.2.2.1,e.2.2.2.2.le⟩

end PurityContact
end OpenQuantumProblem15

end

/- OQP15.Saturation -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace PurityContact

variable {n m : ℕ}

theorem rotation {R U : State n m} (hr : IsAbsolutelyPPT R)
    (hu : U ∈ Matrix.unitaryGroup _ ℂ) : IsAbsolutelyPPT (U * R * star U) := by
  intro V hv
  simpa only [star_mul,Matrix.mul_assoc] using hr (V*U) (Submonoid.mul_mem _ hv hu)

theorem saturate_pair (hn : 2 ≤ n) (hm : 2 ≤ m)
    {R W : State n m} (hr : IsDensityMatrix R)
    (hw : IsProductPositive W) (ht : W.trace.re = 1) (hneg : (W*R).trace.re ≤ 0)
    (hb : (R*R).trace.re ≤ 1 / ((n:ℝ)*m-1)) :
    W = 1 - ((n:ℝ)*m-1) • R ∧ (W*W).trace.re = 1 ∧
    (W*R).trace.re = 0 ∧ (R*R).trace.re = 1 / ((n:ℝ)*m-1) := by
  let p := (n:ℝ)*m-1
  have hpos : 0 < p := by
    have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
    have hm' : 2 ≤ (m:ℝ) := by exact_mod_cast hm
    unfold p
    nlinarith
  have hH : (residual W R p).IsHermitian := by
    rw [residual,IsHermitian,conjTranspose_sub,conjTranspose_add,conjTranspose_smul,
      hw.1.eq,hr.1.isHermitian.eq,star_trivial,conjTranspose_one]
  have e := residual_identity (W:=W) (R:=R) ht hr.2 p
  rw [Bridge.re_trace_mul_self hH] at e
  have hw2 := bp_frobenius_sq_le_trace_sq W hw
  rw [ht,one_pow] at hw2
  have h := mul_le_mul_of_nonneg_left hb (sq_nonneg p)
  change p^2 * (R*R).trace.re ≤ p^2 * (1/p) at h
  have hd : p^2 * (1/p) = p := by field_simp
  rw [hd] at h
  have hg := mul_nonpos_of_nonneg_of_nonpos hpos.le hneg
  have hz : 0 ≤ ∑ i, ∑ j, ‖residual W R p i j‖^2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ep : (n:ℝ)*m = p+1 := by unfold p; ring
  refine ⟨?_,by linarith only [e,h,hg,hz,ep,hw2],?_,?_⟩
  · have hzero : residual W R p = 0 := by
      ext i j : 2
      have hi := Finset.single_le_sum (s := Finset.univ)
        (f := fun a => ∑ b, ‖residual W R p a b‖^2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have hj := Finset.single_le_sum (s := Finset.univ)
        (f := fun b => ‖residual W R p i b‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      apply norm_eq_zero.mp
      nlinarith only [hj.trans hi,e,h,hg,ep,hw2]
    exact eq_sub_of_add_eq (sub_eq_zero.mp hzero)
  · apply le_antisymm hneg
    apply nonneg_of_mul_nonneg_right _ hpos
    linarith only [e,h,hw2,hz,ep]
  · apply le_antisymm hb
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hpos)
    change p^2 * (1/p) ≤ _
    rw [hd]
    linarith only [e,hg,hw2,hz,ep]

theorem saturate (hn : 2 ≤ n) (hm : 2 ≤ m)
    {R W : State n m} (hp : (R,W) ∈ closure (bad n m))
    (hb : (R*R).trace.re ≤ 1 / ((n:ℝ)*m-1)) :
    W = 1 - ((n:ℝ)*m-1) • R ∧ (W*W).trace.re = 1 ∧
    (W*R).trace.re = 0 ∧ (R*R).trace.re = 1 / ((n:ℝ)*m-1) := by
  obtain ⟨hr,_,hw,ht,hneg⟩ := limits hp
  exact saturate_pair hn hm hr hw ht hneg hb

/-- No loss of generality in looking only at limits satisfying all contact equalities. -/
theorem beyond_of_no_contact (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hex : ∀ R W : State n m, (R,W) ∈ closure (bad n m) →
      W = 1 - ((n:ℝ)*m-1) • R → (W*W).trace.re = 1 →
      (W*R).trace.re = 0 → False) :
    ∃ η : ℝ, 0 < η ∧ ∀ R : State n m, IsDensityMatrix R → IsAbsolutelyPPT R →
      (R*R).trace.re ≤ 1 / ((n:ℝ)*m-1)+η → IsAbsolutelySeparable R := by
  let f (p : State n m × State n m) := (p.1*p.1).trace.re
  have hc : Continuous f :=
    Complex.continuous_re.comp (cont_trace.comp (continuous_fst.mul continuous_fst))
  let t := 1 / ((n:ℝ)*m-1)
  have he : ∃ η : ℝ, 0 < η ∧ ∀ p ∈ bad n m, t+η < f p := by
    by_cases h : (bad n m).Nonempty
    · obtain ⟨⟨R,W⟩,hp,hmin⟩ := compact_bad.exists_isMinOn
        (h.mono subset_closure) hc.continuousOn
      have hh : t < f (R,W) := by
        by_contra! hle
        obtain ⟨he,hs,hz,_⟩ := saturate hn hm hp hle
        exact hex R W hp he hs hz
      refine ⟨(f (R,W)-t)/2,by linarith,fun q hq => ?_⟩
      exact lt_of_lt_of_le (by linarith : t+(f (R,W)-t)/2 < f (R,W))
        (hmin (subset_closure hq))
    · exact ⟨1,one_pos,fun p hp => (h ⟨p,hp⟩).elim⟩
  obtain ⟨η,hη,hb⟩ := he
  refine ⟨η,hη,fun R hr ha h U hu => ?_⟩
  by_contra hns
  have hr' := Bridge.isDensityMatrix_conj hr hu
  obtain ⟨W,hw,ht,hneg⟩ := separate (by omega : 0 < n) (by omega : 0 < m) hr' hns
  have hh := hb (U * R * star U,W) ⟨hr',rotation ha hu,hw,ht,hneg⟩
  simp only [f,Bridge.trace_conj_mul_conj hu] at hh
  exact hh.not_ge h

end PurityContact

end OpenQuantumProblem15

end

/- OQP15.Interior -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace PurityContact

variable {n m : ℕ}

abbrev Vec (n m : ℕ) := Fin n × Fin m → ℂ

theorem mass (v : Vec n m) : star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Bridge.trace_vecMulVec_self_star,trace_vecMulVec,dotProduct_comm]

theorem normalize {v : Vec n m} (hv : v ≠ 0) :
    ∃ c : ℝ, star (c • v) ⬝ᵥ (c • v) = 1 := by
  let s := ∑ i, ‖v i‖^2
  have hs : 0 < s := Bridge.sum_norm_sq_pos hv
  refine ⟨(Real.sqrt s)⁻¹,?_⟩
  rw [star_smul,star_trivial,smul_dotProduct,dotProduct_smul,mass,
    Complex.real_smul,Complex.real_smul,← mul_assoc,← sq,← Complex.ofReal_pow,
    inv_pow,Real.sq_sqrt hs.le]
  exact_mod_cast inv_mul_cancel₀ hs.ne'

theorem det_ne_of_bound {A : State n m} {ε : ℝ} (he : 0 < ε)
    (h : ∀ v : Vec n m, star v ⬝ᵥ v = 1 → ε ≤ (star v ⬝ᵥ A.mulVec v).re) :
    A.det ≠ 0 := by
  intro hd
  obtain ⟨v,hv,hz⟩ := exists_mulVec_eq_zero_iff.mpr hd
  obtain ⟨c,hc⟩ := normalize hv
  have hb := h _ hc
  rw [Matrix.mulVec_smul,hz,smul_zero,dotProduct_zero,Complex.zero_re] at hb
  exact he.not_ge hb

theorem compact_units : IsCompact {v : Vec n m | star v ⬝ᵥ v = 1} := by
  have hc : Continuous (fun v : Vec n m => star v ⬝ᵥ v) := by
    unfold dotProduct
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).star.mul (continuous_apply i)
  apply (isCompact_univ_pi (fun _ : Fin n × Fin m => isCompact_closedBall (0:ℂ) 1)).of_isClosed_subset
    (isClosed_eq hc continuous_const)
  intro v hv i _
  rw [Metric.mem_closedBall,dist_zero_right]
  change star v ⬝ᵥ v = 1 at hv
  rw [mass] at hv
  have h : ∑ j, ‖v j‖^2 = 1 := by exact_mod_cast hv
  have hi := Finset.single_le_sum (s := Finset.univ) (f := fun j => ‖v j‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith

theorem cont_pair : Continuous (fun p : State n m × Vec n m =>
    (star p.2 ⬝ᵥ p.1.mulVec p.2).re) := by
  apply Complex.continuous_re.comp
  simp only [mulVec,dotProduct,Pi.star_apply]
  refine continuous_finsetSum _ fun i _ =>
    (((continuous_apply i).comp continuous_snd).star.mul ?_)
  exact continuous_finsetSum _ fun j _ =>
    (continuous_fst.matrix_elem i j).mul ((continuous_apply j).comp continuous_snd)

theorem positive {A : State n m} (ha : A.PosSemidef) (hd : A.det ≠ 0)
    {v : Vec n m} (hv : star v ⬝ᵥ v = 1) : 0 < (star v ⬝ᵥ A.mulVec v).re := by
  have hn : v ≠ 0 := by intro h; simp [h] at hv
  exact (Complex.pos_iff.mp ((ha.posDef_iff_det_ne_zero.mpr hd).dotProduct_mulVec_pos hn)).1

def gap (n m : ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ R : State n m, IsDensityMatrix R → IsAbsolutelyPPT R → ¬ IsSeparable R →
    (∀ v : Vec n m, star v ⬝ᵥ v = 1 → ε ≤ (star v ⬝ᵥ R.mulVec v).re) ∧
    (∀ v : Vec n m, star v ⬝ᵥ v = 1 → ε ≤ (star v ⬝ᵥ (partialTranspose R).mulVec v).re)

theorem singular_of_gap (h : gap n m) {R : State n m} (hr : IsDensityMatrix R)
    (ha : IsAbsolutelyPPT R) (hd : (partialTranspose R).det = 0) : IsSeparable R := by
  by_contra he
  obtain ⟨_,hε,hb⟩ := h
  exact det_ne_of_bound hε (hb R hr ha he).2 hd

theorem gap_of_limits (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hx : ∀ R W : State n m, (R,W) ∈ closure (bad n m) →
      R.det ≠ 0 ∧ (partialTranspose R).det ≠ 0) : gap n m := by
  let S := (closure (bad n m)) ×ˢ {v : Vec n m | star v ⬝ᵥ v = 1}
  have hc : IsCompact S := compact_bad.prod compact_units
  let f (p : (State n m × State n m) × Vec n m) :=
    min (star p.2 ⬝ᵥ p.1.1.mulVec p.2).re
      (star p.2 ⬝ᵥ (partialTranspose p.1.1).mulVec p.2).re
  have hf : Continuous f :=
    (cont_pair.comp (continuous_fst.fst.prodMk continuous_snd)).min
      (cont_pair.comp ((cont_pt.comp continuous_fst.fst).prodMk continuous_snd))
  have hb : ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ S, ε ≤ f p := by
    by_cases h : S.Nonempty
    · obtain ⟨⟨⟨R,W⟩,v⟩,⟨hp,hv⟩,hmin⟩ := hc.exists_isMinOn h hf.continuousOn
      have hh := limits hp
      have ha : IsAbsolutelyPPT R := hh.2.1
      have ht : (partialTranspose R).PosSemidef := by
        simpa [IsPPT] using ha 1 (Submonoid.one_mem _)
      refine ⟨_,?_,fun _ hq => hmin hq⟩
      exact lt_min (positive hh.1.1 (hx R W hp).1 hv) (positive ht (hx R W hp).2 hv)
    · exact ⟨1,one_pos,fun p hp => (h ⟨p,hp⟩).elim⟩
  obtain ⟨ε,hε,h⟩ := hb
  refine ⟨ε,hε,fun R hr ha he => ?_⟩
  obtain ⟨W,hw,ht,hneg⟩ := separate (by omega : 0 < n) (by omega : 0 < m) hr he
  have hp : (R,W) ∈ bad n m := ⟨hr,ha,hw,ht,hneg⟩
  exact ⟨fun v hv => (le_min_iff.mp (h ((R,W),v) ⟨subset_closure hp,hv⟩)).1,
    fun v hv => (le_min_iff.mp (h ((R,W),v) ⟨subset_closure hp,hv⟩)).2⟩

end PurityContact
end OpenQuantumProblem15

end

/- OQP15.KondraLimit -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace PurityContact

open Filter Topology
variable {n m : ℕ}

def pptBad (n m : ℕ) : Set (State n m) :=
  {R | IsDensityMatrix R ∧ IsPPT R ∧ ¬ IsSeparable R}

theorem ratio_limit (t : ℝ)
    (h : ∀ η : ℝ, 0 < η → ∃ R ∈ pptBad n m, ∃ a b : ℝ, 0 < b ∧ a/b ≤ t + η ∧
      ∀ v : Vec n m, star v ⬝ᵥ v = 1 →
        b ≤ (star v ⬝ᵥ R.mulVec v).re ∧ (star v ⬝ᵥ R.mulVec v).re ≤ a) :
    ∃ R ∈ closure (pptBad n m), IsDensityMatrix R ∧ IsPPT R ∧
      ∀ v w : Vec n m, star v ⬝ᵥ v = 1 → star w ⬝ᵥ w = 1 →
        (star v ⬝ᵥ R.mulVec v).re ≤ t * (star w ⬝ᵥ R.mulVec w).re := by
  let e (i : ℕ) := 1 / ((i:ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose X hX a b hb hr hv using fun i : ℕ => h (e i) (by unfold e; positivity)
  have hc : IsCompact (closure (pptBad n m)) :=
    compact_box.of_isClosed_subset isClosed_closure (closure_minimal
      (fun _ hx => density_box hx.1) compact_box.isClosed)
  let : FirstCountableTopology (State n m) :=
    inferInstanceAs (FirstCountableTopology (Fin n × Fin m → Fin n × Fin m → ℂ))
  obtain ⟨R,hR,φ,hφ,hlim⟩ := hc.tendsto_subseq (fun i => subset_closure (hX i))
  have hd : IsDensityMatrix R := closed_density.mem_of_tendsto hlim
    (Eventually.of_forall fun i => (hX (φ i)).1)
  have ht : IsPPT R := (closed_psd.preimage cont_pt).mem_of_tendsto hlim
    (Eventually.of_forall fun i => (hX (φ i)).2.1)
  refine ⟨R,hR,hd,ht,fun v w hu hw => ?_⟩
  have H (u : Vec n m) := (Complex.continuous_re.comp (cont_form u)).continuousAt.tendsto.comp hlim
  have he' : Tendsto (fun i => t + e (φ i)) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).add (he.comp hφ.tendsto_atTop)
  refine le_of_tendsto_of_tendsto (H v) (he'.mul (H w)) (Eventually.of_forall fun i => ?_)
  let k := φ i
  have h0 := (hb k).trans_le ((hv k v hu).1.trans (hv k v hu).2)
  have hp := (div_pos h0 (hb k)).le.trans (hr k)
  exact (hv k v hu).2.trans (((div_le_iff₀ (hb k)).mp (hr k)).trans
    (mul_le_mul_of_nonneg_left (hv k w hw).1 hp))

theorem ratio_gain (t : ℝ)
    (hx : ∀ R ∈ closure (pptBad n m), IsDensityMatrix R → IsPPT R →
      (∀ v w : Vec n m, star v ⬝ᵥ v = 1 → star w ⬝ᵥ w = 1 →
        (star v ⬝ᵥ R.mulVec v).re ≤ t * (star w ⬝ᵥ R.mulVec w).re) → False) :
    ∃ η : ℝ, 0 < η ∧ ∀ R : State n m, IsDensityMatrix R → IsPPT R →
      (∃ a b : ℝ, 0 < b ∧ a/b ≤ t + η ∧ ∀ v : Vec n m, star v ⬝ᵥ v = 1 →
        b ≤ (star v ⬝ᵥ R.mulVec v).re ∧ (star v ⬝ᵥ R.mulVec v).re ≤ a) → IsSeparable R := by
  by_contra! h
  have hh := ratio_limit (n:=n) (m:=m) t (by
    intro η he
    obtain ⟨R,hr,hp,ha,hns⟩ := h η he
    exact ⟨R,⟨hr,hp,hns⟩,ha⟩)
  obtain ⟨R,hr,hd,hp,hs⟩ := hh
  exact hx R hr hd hp hs

end PurityContact
end OpenQuantumProblem15

end
