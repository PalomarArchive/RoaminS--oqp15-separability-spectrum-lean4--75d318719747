module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.Superlinear
public import OQP15.Reduction

@[expose] public section

/- OQP15.PhaseCap -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace RankThree

abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

noncomputable def U (j t v : ℝ) := t^2-2*j*t*v+j*(j+1)*v^2

theorem upper (a b c v j : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ha' : a ≤ v) (hb' : b ≤ v) (hc' : c ≤ v) (hj : j = 1 ∨ j = 2) :
    a^2+b^2+c^2 ≤ U j (a+b+c) v := by
  unfold U
  rcases hj with rfl|rfl
  · rcases (ha.trans ha').eq_or_lt with h|h
    · subst v
      rw [le_antisymm ha' ha,le_antisymm hb' hb,le_antisymm hc' hc]
      norm_num
    apply le_of_mul_le_mul_left _ h
    linarith only [mul_nonneg (mul_nonneg ha hb) hc,
      mul_nonneg (mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb')) (sub_nonneg.mpr hc')]
  · linarith only [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb'),
      mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hc'),
      mul_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr hc')]

theorem purity {A : Mat} {v j : ℝ} (ha : A.PosSemidef)
    (hv : ((v:ℂ) • (1:Mat) - A).PosSemidef) (hj : j = 1 ∨ j = 2) :
    A.trace.re ≤ 3*v ∧ A.trace.re^2 ≤ 3*(A*A).trace.re ∧
    (A*A).trace.re ≤ U j A.trace.re v := by
  obtain ⟨V,d,hV,he⟩ := GurvitsBarnum.Contr.exists_cdiag_of_isHermitian ha.isHermitian
  let D := diagonal (fun i => (d i:ℂ))
  have hu : V ∈ unitaryGroup _ ℂ := mem_unitaryGroup_iff'.mpr hV
  change A = V * D * star V at he
  have ee : Vᴴ * A * V = D := by
    rw [he,← Matrix.mul_assoc,← Matrix.mul_assoc,hV,Matrix.one_mul,
      Matrix.mul_assoc,mem_unitaryGroup_iff'.mp hu,Matrix.mul_one]
  have hD := ha.conjTranspose_mul_mul_same V
  have hB := hv.conjTranspose_mul_mul_same V
  rw [Matrix.mul_sub,Matrix.sub_mul,ee,Matrix.mul_smul,mul_one,Matrix.smul_mul,hV] at hB
  rw [ee] at hD
  have lo (i) : 0 ≤ d i := by
    simpa [D] using (Complex.nonneg_iff.mp (hD.diag_nonneg (i:=i))).1
  have hi (i) : d i ≤ v := by
    simpa [D] using (Complex.nonneg_iff.mp (hB.diag_nonneg (i:=i))).1
  have et : A.trace.re = d 0+d 1+d 2 := by
    rw [he,trace_mul_cycle,mem_unitaryGroup_iff'.mp hu,Matrix.one_mul]
    simp [D,Fin.sum_univ_succ,add_assoc]
  have eq : (A*A).trace.re = d 0^2+d 1^2+d 2^2 := by
    rw [he,Bridge.trace_conj_mul_conj hu]
    unfold D
    rw [diagonal_mul_diagonal,trace_diagonal]
    simp [Fin.sum_univ_succ,← pow_two,← Complex.ofReal_pow,add_assoc]
  rw [et,eq]
  exact ⟨by linarith [hi 0,hi 1,hi 2],
    by nlinarith [sq_nonneg (d 0-d 1),sq_nonneg (d 0-d 2),sq_nonneg (d 1-d 2)],
    upper _ _ _ _ j (lo 0) (lo 1) (lo 2) (hi 0) (hi 1) (hi 2) hj⟩

end RankThree
end OpenQuantumProblem15

end

/- OQP15.PhaseFourth -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace RankThree
open Design

abbrev I := Fin 3
abbrev Ph := Labels I

noncomputable def blend (X : I → Mat) (a : Ph) : Mat := ∑ i, (z a i) • X i
noncomputable def red (B : Mat) : Mat := B * Bᴴ
noncomputable def pur (B : Mat) : ℂ := (red B * red B).trace

theorem contraction (F : I → I → I → I → ℂ) :
    (∑ a : Ph, ∑ i, ∑ j, ∑ k, ∑ l, mon i j l k a * F i j k l) =
      (Fintype.card Ph : ℂ) *
        ((∑ i, ∑ j, F i i j j) + (∑ i, ∑ j, F i j j i) - ∑ i, F i i i i) := by
  have ee : (∑ a : Ph, ∑ i, ∑ j, ∑ k, ∑ l, mon i j l k a * F i j k l) =
      ∑ i, ∑ j, ∑ k, ∑ l, (∑ a : Ph, mon i j l k a) * F i j k l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
  rw [ee]
  simp only [Design.flip,sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp [ite_and,ite_mul,Finset.sum_ite_irrel,← Finset.mul_sum,mul_sub,mul_add]

theorem reverse_sum (F : I → I → I → I → ℂ) :
    (∑ i, ∑ j, ∑ k, ∑ l, F i j k l) = ∑ i, ∑ j, ∑ k, ∑ l, F l k j i := by
  let e : Equiv.Perm (I × I × I × I) :=
    ⟨fun p => (p.2.2.2,p.2.2.1,p.2.1,p.1),fun p => (p.2.2.2,p.2.2.1,p.2.1,p.1),
      fun _ => rfl,fun _ => rfl⟩
  have he (p : I × I × I × I) : e p = (p.2.2.2,p.2.2.1,p.2.1,p.1) := rfl
  simpa only [Fintype.sum_prod_type,he] using
    (Equiv.sum_comp e (fun p => F p.1 p.2.1 p.2.2.1 p.2.2.2)).symm

theorem expand (X : I → Mat) (a : Ph) :
    pur (blend X a) =
      ∑ i, ∑ j, ∑ k, ∑ l, mon i j l k a * (X i * (X j)ᴴ * (X k * (X l)ᴴ)).trace := by
  symm
  rw [reverse_sum]
  simp only [pur,red,blend,conjTranspose_sum,conjTranspose_smul,Matrix.sum_mul,
    Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,trace_sum,trace_smul,smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  unfold mon
  ring

theorem phase_identity (X : I → Mat) :
    let A := ∑ i, red (X i)
    let B := ∑ i, red ((X i)ᴴ)
    (∑ a : Ph, (pur (blend X a)).re) =
      (Fintype.card Ph:ℝ) * ((A*A).trace.re+(B*B).trace.re-∑ i, (pur (X i)).re) := by
  have he (i j : I) : (X i * (X j)ᴴ * (X j * (X i)ᴴ)).trace =
      (red ((X i)ᴴ) * red ((X j)ᴴ)).trace := by
    simp only [red,conjTranspose_conjTranspose,← Matrix.mul_assoc]
    rw [trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  have hh := contraction (fun i j k l => (X i * (X j)ᴴ * (X k * (X l)ᴴ)).trace)
  have ed (i j : I) : (X i * (X i)ᴴ * (X j * (X j)ᴴ)).trace =
      (red (X i) * red (X j)).trace := rfl
  simp only [← expand,ed,he] at hh
  rw [← Complex.re_sum,hh]
  simp [Matrix.mul_sum,Matrix.sum_mul,trace_sum,Complex.re_sum,pur,Complex.mul_re]
  exact congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm

end RankThree
end OpenQuantumProblem15

end

/- OQP15.PhaseUpper -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace RankThree
open Design

theorem lower (A : Mat) (h : A.IsHermitian) :
    A.trace.re^2 ≤ 3*(A*A).trace.re := by
  rw [Bridge.re_trace_mul_self h]
  have e : A.trace.re = ∑ i, (A i i).re := by simp [Matrix.trace,Complex.re_sum]
  rw [e]
  have hcs : (∑ i, (A i i).re)^2 ≤ 3 * ∑ i, (A i i).re^2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => (A i i).re)
  apply hcs.trans
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
  have he : (A i i).re^2 ≤ ‖A i i‖^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (A i i)) 2
  exact he.trans (Finset.single_le_sum (f := fun j => ‖A i j‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem phase_bound (X : I → Mat) (t v j : ℝ) (u : I → ℝ)
    (ht : (∑ i, (red (X i)).trace.re) = t)
    (hax : ∀ i, (pur (X i)).re ≤ u i)
    (htr : ∀ a : Ph, (red (blend X a)).trace.re = t)
    (hcap : ∀ a : Ph, ((v:ℂ) • (1:Mat) - red (blend X a)).PosSemidef)
    (hj : j = 1 ∨ j = 2) :
    2*t^2 ≤ 3*(U j t v + ∑ i, u i) := by
  let A := ∑ i, red (X i)
  let B := ∑ i, red ((X i)ᴴ)
  have ha : A.IsHermitian := by
    simp [A,red,Matrix.IsHermitian,conjTranspose_sum]
  have hb : B.IsHermitian := by
    simp [B,red,Matrix.IsHermitian,conjTranspose_sum]
  have h1 := lower A ha
  have h2 := lower B hb
  have he : A.trace.re = t := by rw [← ht]; simp [A,Complex.re_sum]
  have he' : B.trace.re = t := by
    have hh (i : I) : (red ((X i)ᴴ)).trace = (red (X i)).trace := by
      rw [red,red,conjTranspose_conjTranspose,trace_mul_comm]
    unfold B
    rw [trace_sum,Complex.re_sum]
    simpa only [hh] using ht
  rw [he] at h1
  rw [he'] at h2
  have hv (a : Ph) : (pur (blend X a)).re ≤ U j t v := by
    have hh := (purity (posSemidef_self_mul_conjTranspose (blend X a)) (hcap a) hj).2.2
    rw [← htr a]
    exact hh
  have hl := Finset.sum_le_sum (s:=Finset.univ) fun a _ => hv a
  rw [phase_identity,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hl
  have hh := le_of_mul_le_mul_left hl (by positivity : 0 < (Fintype.card Ph : ℝ))
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hax i
  change (A*A).trace.re + (B*B).trace.re - _ ≤ _ at hh
  linarith only [h1,h2,hh,hs]

end RankThree
end OpenQuantumProblem15

end

/- OQP15.PhaseFrame -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace RankThree
open Design GurvitsBarnum.Contr

structure Frame (X : I → Mat) (k : I → ℝ) : Prop where
  gram : ∀ i j, (X i * (X j)ᴴ).trace = if i=j then (k i:ℂ) else 0
  bdd : ∀ u w : I → ℂ, vn (fun i => star u ⬝ᵥ ((X i)ᴴ *ᵥ w)) ≤ vn u * vn w

variable {X : I → Mat} {k : I → ℝ}

theorem Frame.cap (h : Frame X k) (c : I → ℂ) :
    (((vn c ^ 2:ℝ):ℂ) • (1:Mat) - red (∑ i, c i • X i)).PosSemidef := by
  let A := ∑ i, c i • X i
  have he : Bdd (vn c) Aᴴ := by
    intro u w
    let y := fun i => star u ⬝ᵥ ((X i)ᴴ *ᵥ w)
    have hh := (norm_dot_le c y).trans (mul_le_mul_of_nonneg_left (h.bdd u w) (vn_nonneg c))
    rw [← mul_assoc] at hh
    simp only [A,conjTranspose_sum,conjTranspose_smul,Matrix.sum_mulVec,dotProduct_sum,
      Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
    exact hh
  have hp := psd_of_bdd (vn_nonneg c) he
  have hc : (vn c^2) • (1:Mat) = ((vn c^2:ℝ):ℂ) • (1:Mat) := by
    ext i j : 2
    rw [Matrix.smul_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
  rw [conjTranspose_conjTranspose,hc] at hp
  exact hp

theorem Frame.axis (h : Frame X k) (i : I) (j : ℝ) (hj : j = 1 ∨ j = 2) :
    k i ≤ 3 ∧ (pur (X i)).re ≤ U j (k i) 1 := by
  have he := h.cap (Pi.single i (1:ℂ))
  have hs : vn (Pi.single i (1:ℂ))^2 = 1 := by
    simp [vn_sq,dotProduct,Pi.single_apply]
  rw [hs] at he
  have ht : (red (X i)).trace.re = k i := by simp [red,h.gram]
  have hc : (((1:ℝ):ℂ) • (1:Mat) - red (X i)).PosSemidef := by
    simpa [Pi.single_apply,ite_smul] using he
  have hu := purity (posSemidef_self_mul_conjTranspose (X i)) hc hj
  change (red (X i)).trace.re ≤ _ ∧ _ ∧ (pur (X i)).re ≤ U j (red (X i)).trace.re 1 at hu
  rw [ht] at hu
  exact ⟨by simpa using hu.1,hu.2.2⟩

noncomputable def scale (D : I → ℝ) (X : I → Mat) (i : I) :=
  (Real.sqrt (D i):ℂ) • X i

theorem scaled (D : I → ℝ) (hD : ∀ i, 0 ≤ D i) (X : I → Mat) (i : I) :
    red (scale D X i) = (D i:ℂ) • red (X i) := by
  simp only [red,scale,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Complex.star_def,Complex.conj_ofReal,← pow_two,← Complex.ofReal_pow,Real.sq_sqrt (hD i)]

theorem Frame.phase (h : Frame X k) (D J : I → ℝ) (hD : ∀ i, 0 ≤ D i)
    (hJ : ∀ i, J i = 1 ∨ J i = 2) (j : ℝ) (hj : j = 1 ∨ j = 2) :
    let t := ∑ i, D i * k i
    2*t^2 ≤ 3*(U j t (∑ i, D i) + ∑ i, (D i)^2*U (J i) (k i) 1) := by
  dsimp only
  refine phase_bound (scale D X) _ _ _ _ ?_ ?_ ?_ ?_ hj
  · simp only [scaled D hD,Matrix.trace_smul,smul_eq_mul]
    simp [red,h.gram]
  · intro i
    have he : pur (scale D X i) = ((D i^2:ℝ):ℂ)*pur (X i) := by
      rw [pur,scaled D hD,Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul]
      simp only [pur,smul_eq_mul,Complex.ofReal_pow]
      ring
    rw [he,Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left (h.axis i _ (hJ i)).2 (sq_nonneg _)
  · intro a
    have he (i : I) : z a i * star (z a i) = 1 := Design.unit _
    have hf (i : I) : (z a i * Real.sqrt (D i)) * star (z a i * Real.sqrt (D i)) = (D i:ℂ) := by
      rw [star_mul,show star (Real.sqrt (D i):ℂ) = Real.sqrt (D i) by simp]
      calc
        _ = z a i * star (z a i) * (Real.sqrt (D i):ℂ)^2 := by ring
        _ = _ := by rw [he,one_mul,← Complex.ofReal_pow,Real.sq_sqrt (hD i)]
    simp only [blend,scale,smul_smul,red,conjTranspose_sum,conjTranspose_smul,Matrix.sum_mul,
      Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,trace_sum,trace_smul,h.gram,smul_eq_mul]
    simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [← Complex.ofReal_re (D i * k i),Complex.ofReal_mul,← hf i]
    congr 1
    ring
  · intro a
    let c (i : I) := z a i * (Real.sqrt (D i):ℂ)
    have he (i : I) : star (c i) * c i = (D i:ℂ) := by
      have hh : z a i * star (z a i) = 1 := Design.unit _
      unfold c
      rw [star_mul,show star (Real.sqrt (D i):ℂ) = Real.sqrt (D i) by simp]
      calc
        _ = z a i * star (z a i) * (Real.sqrt (D i):ℂ)^2 := by ring
        _ = _ := by rw [hh,one_mul,← Complex.ofReal_pow,Real.sq_sqrt (hD i)]
    have hh : vn c^2 = ∑ i, D i := by
      simp only [vn_sq,dotProduct,Pi.star_apply,he,Complex.re_sum,Complex.ofReal_re]
    have hc := h.cap c
    rw [hh] at hc
    simpa only [blend,scale,smul_smul,c] using hc

end RankThree
end OpenQuantumProblem15

end

/- OQP15.PhaseTriple -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace RankThree

theorem high_pair (a b c u v w : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ c) (hc : c ≤ 2)
    (hu : v ≤ u) (hw : 0 ≤ w)
    (h0 : 2*(u+v+w) ≤ 1) (h1 : 23*u+20*v+14*w ≤ 10)
    (hm : 0 ≤ -2*(a+b)+a^2+b^2+c^2+(a+b-c)^2/3)
    (hp : 0 ≤ 4-16*(a+b)+(a+b)^2+3*(a^2+b^2)) :
    (2+a)*u+(2+b)*v+(2-c)*w ≤ 1 := by
  have he : a+b ≤ 3/10 := by
    by_contra! h
    linarith only [hp,h,mul_nonneg ha hb,
      mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr (hs.trans hc))]
  have hh : 2*(a+b) ≤ c := by
    by_contra! h
    have hg : 0 ≤ a+b := add_nonneg ha hb
    have hd : (a+b-c)^2 ≤ (a+b)^2 := by
      nlinarith only [sq_nonneg (a+b),mul_nonneg (hg.trans hs) (sub_nonneg.mpr h.le)]
    have hf : c^2 ≤ (2*(a+b))^2 := pow_le_pow_left₀ (hg.trans hs) h.le 2
    have ht : 0 < a+b := by linarith only [h,hs]
    linarith only [hm,mul_nonneg ha hb,hd,hf,
      mul_nonneg hg (sub_nonneg.mpr he),ht]
  linarith only [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr he),
    mul_le_mul_of_nonneg_left h1 (add_nonneg ha hb),mul_le_mul_of_nonneg_left hu hb,
    mul_le_mul_of_nonneg_right hh hw]

set_option maxHeartbeats 1500000 in
theorem Frame.triple {X : I → Mat} {k : I → ℝ} (h : Frame X k)
    (hk : ∀ i, 0 ≤ k i) (hord : Antitone k) (hs : k 0+k 1+k 2 ≤ 6)
    (u v w : ℝ) (hu : v ≤ u) (hv : w ≤ v) (hw : 0 ≤ w)
    (h0 : 2*(u+v+w) ≤ 1) (h1 : 23*u+20*v+14*w ≤ 10)
    (h2 : 3*u+v+w ≤ 1) : k 0*u+k 1*v+k 2*w ≤ 1 := by
  have ha := (h.axis 0 2 (Or.inr rfl)).1
  have hc : k 2 ≤ k 1 := hord (by decide)
  have he : k 1 ≤ k 0 := hord (by decide)
  rcases le_total (k 1) 2 with hb|hb
  · have hm := h.phase ![1,1,1] ![2,1,1] (by intro i; fin_cases i <;> norm_num)
      (by intro i; fin_cases i <;> norm_num) 1 (Or.inl rfl)
    have hp := h.phase ![2,1,0] ![2,1,1] (by intro i; fin_cases i <;> norm_num)
      (by intro i; fin_cases i <;> norm_num) 2 (Or.inr rfl)
    norm_num [Fin.sum_univ_succ,U] at hm hp
    have H := interpolate (k 0-2) (2-k 1) (2-k 2) u v w (hw.trans (hv.trans hu)) hv hw
      h0 h1 h2 (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith only [hm]) (by linarith only [hp])
    linarith only [H]
  · have hm := h.phase ![1,1,1] ![2,2,1] (by intro i; fin_cases i <;> norm_num)
      (by intro i; fin_cases i <;> norm_num) 1 (Or.inl rfl)
    have hp := h.phase ![1,1,0] ![2,2,1] (by intro i; fin_cases i <;> norm_num)
      (by intro i; fin_cases i <;> norm_num) 2 (Or.inr rfl)
    norm_num [Fin.sum_univ_succ,U] at hm hp
    have H := high_pair (k 0-2) (k 1-2) (2-k 2) u v w (by linarith) (by linarith)
      (by linarith) (by linarith [hk 2]) hu hw h0 h1
      (by linarith only [hm]) (by linarith only [hp])
    linarith only [H]

end RankThree
end OpenQuantumProblem15

end

/- OQP15.PhaseMajor -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace RankThree
open SpectrumTest Finset

abbrev J := Fin 3 × Fin 3
abbrev Big := PurityContact.State 3 3

theorem major (v : ℕ → J) (d : J → ℝ)
    (hv : Set.InjOn v (Set.Iio 9)) (ho : ∀ i j, i ≤ j → j < 9 → d (v j) ≤ d (v i))
    (hall : ∀ a, ∃ i < 9, v i = a) (f : I → J) (hf : Function.Injective f)
    (k : I → ℝ) (hk : ∀ i, 0 ≤ k i) (hord : Antitone k) :
    (∑ i, k i*d (f i)) ≤ k 0*d (v 0)+k 1*d (v 1)+k 2*d (v 2) := by
  have he (S : Finset J) (hS : S.card < 9) :
      ∑ i ∈ S, d i ≤ ∑ j ∈ range S.card, d (v j) := by
    let H := (range S.card).image v
    have hh : Set.InjOn v ↑(range S.card) := fun _ hi _ hj =>
      hv ((mem_range.mp hi).trans hS) ((mem_range.mp hj).trans hS)
    have hc : S.card = H.card := by unfold H; rw [card_image_of_injOn hh,card_range]
    rw [← sum_image_head v hv hS.le d]
    apply head_max _ _ hc _ (d (v S.card))
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact ho i _ (mem_range.mp hi).le hS
    · intro a ha
      obtain ⟨j,hj,rfl⟩ := hall a
      exact ho _ _ (le_of_not_gt fun h => ha (mem_image.mpr ⟨j,mem_range.mpr h,rfl⟩)) hj
  have h01 : f 0 ≠ f 1 := hf.ne (by decide)
  have h02 : f 0 ≠ f 2 := hf.ne (by decide)
  have h12 : f 1 ≠ f 2 := hf.ne (by decide)
  have h1 := he {f 0} (by simp)
  have h2 := he {f 0,f 1} (by simp [h01])
  have h3 := he {f 0,f 1,f 2} (by simp [h01,h02,h12])
  norm_num [h01,h02,h12,sum_range_succ,Fin.sum_univ_succ] at h1 h2 h3 ⊢
  linarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr (hord (by decide : (0:I) ≤ 1))),
    mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr (hord (by decide : (1:I) ≤ 2))),
    mul_le_mul_of_nonneg_left h3 (hk 2)]

theorem estimate {T : Big} (hd : IsDensityMatrix T) (ha : IsAbsolutelyPPT T)
    {X : I → Mat} {k : I → ℝ} (h : Frame X k) (hk : ∀ i, 0 ≤ k i)
    (hord : Antitone k) (hs : k 0+k 1+k 2 ≤ 6) (f : I → J) (hf : Function.Injective f) :
    ∑ i, k i*(T (f i) (f i)).re ≤ 1 := by
  let d := fun i => (T i i).re
  have hc : Fintype.card J = 9 := by simp [J]
  obtain ⟨v,hv,ho,hall⟩ := sorted d hc (by decide)
  let H := (range 3).image v
  let S := Hᶜ
  let t := (∑ j ∈ S, d j) / (S.card:ℝ)
  have he := tail v hv hc (by decide : 3 < 9)
  have hS : S.card = 6 := he.1
  have hpos : (0:ℝ) < S.card := by rw [hS]; norm_num
  have et : t * S.card = ∑ j ∈ S, d j := div_mul_cancel₀ _ hpos.ne'
  have hn : d (v 0)+d (v 1)+d (v 2)+6*t = 1 := by
    have hd1 : ∑ i, d i = 1 := by
      simpa [Matrix.trace,Complex.re_sum,d] using congrArg Complex.re hd.2
    have hh : (∑ i ∈ H, d i) + (∑ i ∈ S, d i) = 1 := (sum_add_sum_compl H d).trans hd1
    rw [sum_image_head v hv (by decide : 3 ≤ 9) d,← et,hS] at hh
    norm_num [sum_range_succ] at hh
    linarith
  have h3 := cut (le_refl 3) (le_refl 3) (by decide : Q 3 ≤ 3) v hv T ha S he.2
  have hu (a b c : ℝ) :
      a*b*(d (v 0)-t)+a*c*(d (v 1)-t)+b*c*(d (v 2)-t) ≤ (a^2+b^2+c^2)*t := by
    have hh := h3 ![a,b,c]
    norm_num [Fin.sum_univ_succ,Q] at hh
    unfold t d
    linarith only [hh]
  have hw := bound_tail v d hv ho hall hc (by decide : 3 < 9) 2 (by decide)
  change t ≤ d (v 2) at hw
  have ht : 0 ≤ t := div_nonneg (sum_nonneg fun i _ =>
    (Complex.nonneg_iff.mp (hd.1.diag_nonneg (i:=i))).1) hpos.le
  apply (major v d hv ho hall f hf k hk hord).trans
  exact h.triple hk hord hs _ _ _ (ho _ _ (by decide) (by decide))
    (ho _ _ (by decide) (by decide)) (ht.trans hw)
    (by linarith only [hu 1 1 1,hn])
    (by linarith only [hu (5/4) (26/25) (4/5),hn,hw,ht])
    (by linarith only [hu 1 1 0,hn])

end RankThree
end OpenQuantumProblem15

end
