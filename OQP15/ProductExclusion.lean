module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.ProductContinuous
public import OQP15.ProductScaled

@[expose] public section

/- OQP15.ProductPassage -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Maximal
open PurityContact Compress Filter Topology
variable {n m : ℕ}

theorem tends_prod {x : ℕ → Fin n → ℂ} {y : ℕ → Fin m → ℂ}
    {a : Fin n → ℂ} {b : Fin m → ℂ}
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun k => Pair.prod (x k) (y k)) atTop (𝓝 (Pair.prod a b)) :=
  (cont_product continuous_fst continuous_snd).continuousAt.tendsto.comp (hx.prodMk_nhds hy)

theorem tends_form {A : ℕ → State n m} {H : State n m} {v : ℕ → Vec n m} {u : Vec n m}
    (hA : Tendsto A atTop (𝓝 H)) (hv : Tendsto v atTop (𝓝 u)) :
    Tendsto (fun k => (form (A k) (v k)).re) atTop (𝓝 (form H u).re) :=
  cont_pair.continuousAt.tendsto.comp (hA.prodMk_nhds hv)

theorem tends_local {t : ℕ → ℂ} (ht : Tendsto t atTop (𝓝 0)) (i : Fin n) (a : Fin n → ℂ) :
    Tendsto (fun k => localVec i a (t k)) atTop (𝓝 a) := by
  simpa only [localVec,zero_smul,add_zero] using
    (tendsto_const_nhds (x:=a)).add (ht.smul (tendsto_const_nhds (x:=axis i)))

theorem limits_scaled {i : Fin n} {j : Fin m}
    {W R H : ℕ → State n m} {X T : ℕ → Vec n m} {r z w : ℕ → ℝ}
    {A : State n m} {B C : Vec n m} {s : ℝ}
    (h : ∀ k, Data i j (W k) (R k) (X k) (T k) (H k) (r k) (z k) (w k))
    (hw : ∀ k, IsProductPositive (W k))
    (hH : Tendsto H atTop (𝓝 A)) (hX : Tendsto X atTop (𝓝 B))
    (hT : Tendsto T atTop (𝓝 C)) (hr : Tendsto r atTop (𝓝 s))
    (hz : Tendsto z atTop (𝓝 0)) (ht : Tendsto w atTop (𝓝 0)) :
    BetaLimit i j A B C s ∧ AlphaLimit i j A B C s := by
  constructor <;> intro a b ha hb c hc
  · have hu := (continuous_phi a b).continuousAt.tendsto.comp hX
    have hv := (continuous_phi a (star b)).continuousAt.tendsto.comp hT
    have hu' := (Complex.continuous_ofReal.continuousAt.tendsto.comp hz).mul hu
    have hv' := (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).mul hv
    have hc' : Tendsto (fun k => betaTest ((z k:ℂ)*phi (X k) a b)
        ((w k:ℂ)*phi (T k) a (star b)) c) atTop (𝓝 0) := by
      have hs := (hu'.div_const c).neg.sub (hv'.star.div_const (star c))
      simp only [Complex.ofReal_zero,zero_mul,zero_div,neg_zero,star_zero,sub_zero] at hs
      exact hs
    have lhs := (tendsto_const_nhds (x:=(2:ℝ))).mul
      (Complex.continuous_re.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x:=star c/c)).mul
      (((Complex.continuous_ofReal.continuousAt.tendsto.comp hr).mul hu).mul hv)))
    exact le_of_tendsto_of_tendsto lhs
      (tends_form hH (tends_prod (tendsto_const_nhds (x:=localVec i a c)) (tends_local hc' j b)))
      (Eventually.of_forall fun k => scaled_beta (h k) (hw k) ha hb hc)
  · have hu := (continuous_phi a b).continuousAt.tendsto.comp hX
    have hv := (continuous_phi a (star b)).continuousAt.tendsto.comp hT
    have hu' := (Complex.continuous_ofReal.continuousAt.tendsto.comp hz).mul hu
    have hv' := (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).mul hv
    have hc' : Tendsto (fun k => alphaTest ((z k:ℂ)*phi (X k) a b)
        ((w k:ℂ)*phi (T k) a (star b)) c) atTop (𝓝 0) := by
      have hs := (hu'.div_const c).neg.sub (hv'.div_const (star c))
      simp only [Complex.ofReal_zero,zero_mul,zero_div,neg_zero,sub_zero] at hs
      exact hs
    have lhs := (tendsto_const_nhds (x:=(2:ℝ))).mul
      (Complex.continuous_re.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x:=star c/c)).mul
      (((Complex.continuous_ofReal.continuousAt.tendsto.comp hr).mul hu).mul hv.star)))
    exact le_of_tendsto_of_tendsto lhs
      (tends_form hH (tends_prod (tends_local hc' i a) (tendsto_const_nhds (x:=localVec j b c))))
      (Eventually.of_forall fun k => scaled_alpha (h k) (hw k) ha hb hc)

end Maximal
end OpenQuantumProblem15

end

/- OQP15.ProductExclusion -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Maximal
open PurityContact Compress Filter Topology
variable {n m : ℕ}

theorem far_closed (i : Fin n) (j : Fin m) : IsClosed {X | Far i j X} := by
  have ha : IsClosed {X : Vec n m | ∀ l, X (i,l) = 0} :=
    closed_all fun l => isClosed_eq (continuous_apply (i,l)) continuous_const
  have hb : IsClosed {X : Vec n m | ∀ k, X (k,j) = 0} :=
    closed_all fun k => isClosed_eq (continuous_apply (k,j)) continuous_const
  exact ha.inter hb

theorem limit_trace {i : Fin n} {j : Fin m}
    {W R H : ℕ → State n m} {X T : ℕ → Vec n m} {r z w : ℕ → ℝ}
    {A D : State n m} {B C : Vec n m} {s : ℝ}
    (h : ∀ k, Data i j (W k) (R k) (X k) (T k) (H k) (r k) (z k) (w k))
    (hH : Tendsto H atTop (𝓝 A)) (hX : Tendsto X atTop (𝓝 B))
    (hT : Tendsto T atTop (𝓝 C)) (hr : Tendsto r atTop (𝓝 s))
    (hz : Tendsto z atTop (𝓝 0)) (ht : Tendsto w atTop (𝓝 0))
    (hR : Tendsto R atTop (𝓝 D)) (he : A *ᵥ center i j = 0)
    (hd : axisProjector i j = 1 - ((n:ℝ)*m-1) • D)
    (hn : 2 ≤ n) (hm : 2 ≤ m) : A.trace.re ≤ 0 := by
  have hc := (continuous_corr (center i j)).continuousAt.tendsto.comp
    ((hX.prodMk_nhds hT).prodMk_nhds hz)
  have hl := Complex.continuous_re.continuousAt.tendsto.comp
    (cont_trace.continuousAt.tendsto.comp ((hH.add ((hr.mul ht).smul hc)).mul hR))
  have hg := le_of_tendsto hl (Eventually.of_forall fun k => (h k).hneg.le)
  simp only [mul_zero,zero_smul,add_zero] at hg
  have hp : 0 < (n:ℝ)*m-1 := by
    have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
    have hm' : 2 ≤ (m:ℝ) := by exact_mod_cast hm
    nlinarith
  have he' : ((n:ℝ)*m-1) • D = 1 - axisProjector i j := by rw [hd,sub_sub_cancel]
  have hu : A * axisProjector i j = 0 := by
    change A * vecMulVec (center i j) (star (center i j)) = 0
    rw [mul_vecMulVec,he]
    simp
  have H0 := mul_nonpos_of_nonneg_of_nonpos hp.le hg
  rw [← Complex.re_ofReal_mul,← Complex.real_smul,← trace_smul,← Matrix.mul_smul,he',
    Matrix.mul_sub,Matrix.mul_one,hu,sub_zero] at H0
  exact H0

theorem limit_exclusion {i : Fin n} {j : Fin m}
    {W R H : ℕ → State n m} {X T : ℕ → Vec n m} {r z w : ℕ → ℝ}
    {A D : State n m} {B C : Vec n m} {s : ℝ}
    (h : ∀ k, Data i j (W k) (R k) (X k) (T k) (H k) (r k) (z k) (w k))
    (hw : ∀ k, IsProductPositive (W k))
    (hH : Tendsto H atTop (𝓝 A)) (hX : Tendsto X atTop (𝓝 B))
    (hT : Tendsto T atTop (𝓝 C)) (hr : Tendsto r atTop (𝓝 s))
    (hz : Tendsto z atTop (𝓝 0)) (ht : Tendsto w atTop (𝓝 0))
    (hR : Tendsto R atTop (𝓝 D)) (hd : axisProjector i j = 1 - ((n:ℝ)*m-1) • D)
    (hn : 2 ≤ n) (hm : 2 ≤ m) (hs : Sized A s)
    (hu : star B ⬝ᵥ B = 1) (hv : star C ⬝ᵥ C = 1) : False := by
  have ha : A.IsHermitian := closed_herm.mem_of_tendsto hH
    (Eventually.of_forall fun k => (h k).hh)
  have hc : IsClosed {Y : State n m | Y *ᵥ center i j = 0} :=
    isClosed_eq (continuous_vec continuous_id (continuous_const (y:=center i j))) continuous_const
  have he : A *ᵥ center i j = 0 := hc.mem_of_tendsto hH (Eventually.of_forall fun k => (h k).he)
  have hg : partialTranspose A *ᵥ center i j = 0 := (hc.preimage cont_pt).mem_of_tendsto
    hH (Eventually.of_forall fun k => (h k).hg)
  have hb : Far i j B := (far_closed i j).mem_of_tendsto hX (Eventually.of_forall fun k => (h k).hx)
  have hf : Far i j C := (far_closed i j).mem_of_tendsto hT (Eventually.of_forall fun k => (h k).ht)
  have hp := limit_trace h hH hX hT hr hz ht hR he hd hn hm
  obtain ⟨hl,hm'⟩ := limits_scaled h hw hH hX hT hr hz ht
  have hdiag : ∀ k, 0 ≤ (A k k).re := by
    rintro ⟨k,l⟩
    by_cases hkl : k = i ∨ l = j
    · have hcont : Continuous (fun Y : State n m => (Y (k,l) (k,l)).re) :=
        Complex.continuous_re.comp (continuous_id.matrix_elem _ _)
      exact ge_of_tendsto (hcont.continuousAt.tendsto.comp hH)
        (Eventually.of_forall fun p => (h p).hdiag _ _ hkl)
    push Not at hkl
    rw [← entry A k l k l]
    exact (on_F hl (axis k) (axis l) (by simp [axis,Ne.symm hkl.1])
      (by simp [axis,Ne.symm hkl.2])).1
  obtain ⟨h0,h1⟩ := limit_impossible hl hm' hb hf hu hv ha hp he hg hdiag
  have hh := hs.2.2
  simp [h0,h1] at hh

end Maximal
end OpenQuantumProblem15

end
