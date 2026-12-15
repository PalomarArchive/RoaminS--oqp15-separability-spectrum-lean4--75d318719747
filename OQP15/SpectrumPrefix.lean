module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.DefectMoment
public import OQP15.KondraLimit

@[expose] public section

/- OQP15.RankBridge -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Design

theorem scalar_energy {ι : Type} (S : Finset ι) (k d x : ι → ℝ)
    (n m t : ℝ) (hn : 3 ≤ n) (hm : 0 < m)
    (hr : 0 < (S.card:ℝ)) (hr' : 2*(S.card:ℝ) ≤ (n-1)*m)
    (hk : ∀ i, 0 ≤ k i) (ht : 0 ≤ t)
    (hQ : m*(∑ i ∈ S, k i ^ 2)+(∑ i ∈ S, k i)^2 ≤ m*(n+1)*(∑ i ∈ S, k i))
    (hD : ∀ i ∈ S, d i ≤ t*(1+x i))
    (hX : (S.card:ℝ)*(∑ i ∈ S, x i ^ 2) ≤ m^2)
    (hT : t*(n*m+∑ i ∈ S, x i) ≤ 1) :
    ∑ i ∈ S, k i * d i ≤ 1 := by
  let L := ∑ i ∈ S, x i * (k i-1)
  have he : ∑ i ∈ S, (k i-1)^2 =
      (∑ i ∈ S, k i^2)-2*(∑ i ∈ S, k i)+(S.card:ℝ) := by
    simp [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  have hv := Finset.sum_nonneg (s:=S) (fun i _ => sq_nonneg (k i-1))
  have hc := Finset.sum_mul_sq_le_sq_mul_sq S x (fun i => k i-1)
  rw [he] at hv hc
  have hh := Bounds.rank_energy n m _ _ _ _ L hn hm hr hr'
    (Finset.sum_nonneg fun i _ => hk i) (sq_sum_le_card_mul_sum_sq (s:=S) (f:=k)) hQ hX hv hc
  have hl : ∑ i ∈ S, k i * (1+x i) ≤ n*m+∑ i ∈ S, x i := by
    unfold L at hh
    simp only [mul_add,sub_mul,mul_one,one_mul,Finset.sum_sub_distrib,
      Finset.sum_add_distrib,mul_comm (x _)] at hh ⊢
    linarith
  apply le_trans _ ((mul_le_mul_of_nonneg_left hl ht).trans hT)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => by
    simpa only [mul_left_comm t] using mul_le_mul_of_nonneg_left (hD i hi) (hk i)

variable {n m r : ℕ}

open PurityContact

theorem diagonalize {K R : State n m} (hk : K.PosSemidef)
    (hr : IsDensityMatrix R) (ha : IsAbsolutelyPPT R)
    (hrank : Module.finrank ℂ (LinearMap.range K.mulVecLin) ≤ r)
    (hrd : r ≤ n*m) :
    ∃ (T : State n m) (S : Finset (Fin n × Fin m)) (k : Fin n × Fin m → ℝ),
      IsDensityMatrix T ∧ IsAbsolutelyPPT T ∧ S.card = r ∧ (∀ i, 0 ≤ k i) ∧
      K.trace.re = ∑ i ∈ S, k i ∧ (K*K).trace.re = ∑ i ∈ S, k i^2 ∧
      (K*R).trace.re = ∑ i ∈ S, k i*(T i i).re := by
  classical
  obtain ⟨U,k,hU,he⟩ := GurvitsBarnum.Contr.exists_cdiag_of_isHermitian hk.isHermitian
  let D := diagonal (fun i => (k i : ℂ))
  have hu : U ∈ Matrix.unitaryGroup _ ℂ := mem_unitaryGroup_iff'.mpr hU
  have hv : star U ∈ Matrix.unitaryGroup _ ℂ := by
    rw [mem_unitaryGroup_iff,star_star]
    exact hU
  change K = U * D * star U at he
  have he' : star U * K * U = D := by
    rw [he,← Matrix.mul_assoc,← Matrix.mul_assoc,(mem_unitaryGroup_iff'.mp hu),Matrix.one_mul,
      Matrix.mul_assoc,mem_unitaryGroup_iff'.mp hu,Matrix.mul_one]
  have hD : D.PosSemidef := by
    rw [← he']
    exact hk.conjTranspose_mul_mul_same U
  have hp (i) : 0 ≤ k i := by
    simpa [D] using (Complex.nonneg_iff.mp (hD.diag_nonneg (i:=i))).1
  have hd : D.rank ≤ r := by
    rw [← he']
    exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hrank)
  let A := Finset.univ.filter fun i => (k i : ℂ) ≠ 0
  have hA : A.card ≤ r := by
    unfold D at hd
    rw [rank_diagonal] at hd
    simpa only [A,Fintype.card_subtype] using hd
  obtain ⟨S,hS,_,hs⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ A) hA
    (by simpa using hrd)
  have hz (i) (hi : i ∉ S) : k i = 0 := by
    by_contra hn
    exact hi (hS (by simp [A,hn]))
  let T := star U * R * star (star U)
  refine ⟨T,S,k,Bridge.isDensityMatrix_conj hr hv,rotation ha hv,hs,hp,?_,?_,?_⟩
  · rw [he,trace_mul_cycle,mem_unitaryGroup_iff'.mp hu,Matrix.one_mul]
    simp only [D,trace_diagonal,Complex.re_sum,Complex.ofReal_re]
    exact (Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => hz i hi)).symm
  · rw [he,Bridge.trace_conj_mul_conj hu]
    unfold D
    rw [diagonal_mul_diagonal,trace_diagonal]
    simp [Complex.re_sum,← pow_two,← Complex.ofReal_pow]
    exact (Finset.sum_subset (Finset.subset_univ S)
      (fun i _ hi => by rw [hz i hi]; norm_num)).symm
  · have ee : (K*R).trace = (D*T).trace := by
      rw [he,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm]
      simp only [T,star_star,Matrix.mul_assoc]
    rw [ee]
    simp [D,Matrix.trace,Complex.re_sum,diagonal_mul]
    exact (Finset.sum_subset (Finset.subset_univ S)
      (fun i _ hi => by rw [hz i hi,zero_mul])).symm

end Design
end OpenQuantumProblem15

end

/- OQP15.RankBudget -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Design
open PurityContact

variable {n m r : ℕ}

/-- A sufficient condition on the diagonals of APPT matrices. -/
def budget (n m r : ℕ) : Prop :=
  ∀ (T : State n m), IsDensityMatrix T → IsAbsolutelyPPT T →
    ∀ S : Finset (Fin n × Fin m), S.card = r →
    ∃ (t : ℝ) (x : Fin n × Fin m → ℝ), 0 ≤ t ∧
      (∀ i ∈ S, (T i i).re ≤ t*(1+x i)) ∧
      (r:ℝ)*(∑ i ∈ S, x i^2) ≤ (m:ℝ)^2 ∧
      t*((n:ℝ)*m+∑ i ∈ S, x i) ≤ 1

theorem of_budget (hn : 3 ≤ n) (hm : n ≤ m) (hr : 0 < r)
    (h2 : 2*r ≤ (n-1)*m) (hb : budget n m r)
    {W R K : State n m} {c : ℝ} (hd : IsDensityMatrix R) (ha : IsAbsolutelyPPT R)
    (hw : IsProductPositive W) (hk : K.PosSemidef) (he : W = (c:ℂ) • 1 - K)
    (hrank : Module.finrank ℂ (LinearMap.range K.mulVecLin) ≤ r) :
    0 ≤ (W*R).trace.re := by
  have hw0 : 0 ≤ W.trace.re := GurvitsBarnum.Witness.trace_re_nonneg_of_blockPositive
    (fun _ hφ h1 => GurvitsBarnum.contractionBound_of_isPositiveMap hφ h1) hw.1 hw.2
  have hk0 := (Complex.nonneg_iff.mp hk.trace_nonneg).1
  have hn' : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hc : 0 ≤ c := by
    apply nonneg_of_mul_nonneg_left _ (show (0:ℝ) < (n:ℝ)*m by positivity)
    rw [he,trace_sub,trace_smul,trace_one] at hw0
    simp [Complex.mul_re] at hw0
    linarith
  have htr : (W*R).trace.re = c - (K*R).trace.re := by
    rw [he,sub_mul,Matrix.smul_mul,one_mul,trace_sub,trace_smul,hd.2]
    simp
  rw [htr]
  rcases hc.eq_or_lt with hc|hc
  · subst c
    simp [he] at hw0
    have hz : K = 0 := hk.trace_eq_zero_iff.mp (by
      apply Complex.ext
      · simp; linarith
      · exact (Complex.nonneg_iff.mp hk.trace_nonneg).2.symm)
    simp [hz]
  have hrd : r ≤ n*m := by
    have h := Nat.mul_le_mul_right m (Nat.sub_le n 1)
    omega
  obtain ⟨T,S,k,hd',ha',hs,hp,ht,hq,hkr⟩ := diagonalize hk hd ha hrank hrd
  obtain ⟨t,x,ht0,hD,hX,hT⟩ := hb T hd' ha' S hs
  have hM := moment hk (show IsProductPositive ((c:ℂ) • 1 - K) by rwa [← he])
  rw [ht,hq] at hM
  have hB : 2*(S.card:ℝ) ≤ ((n:ℝ)-1)*m := by
    rw [hs]
    have h2' : 2*(r:ℝ) ≤ ((n-1:ℕ):ℝ)*m := by exact_mod_cast h2
    rwa [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at h2'
  have hQ : (m:ℝ)*(∑ i ∈ S, (k i/c)^2)+(∑ i ∈ S, k i/c)^2 ≤
      (m:ℝ)*(n+1)*(∑ i ∈ S, k i/c) := by
    simp only [div_pow,← Finset.sum_div]
    field_simp
    linarith only [hM]
  rw [← hs] at hX
  have h := scalar_energy S (fun i => k i/c) (fun i => (T i i).re) x n m t hn' hm'
    (by rw [hs]; positivity) hB (fun i => div_nonneg (hp i) hc.le) ht0 hQ hD hX hT
  simp only [div_mul_eq_mul_div,← Finset.sum_div] at h
  rw [hkr]
  exact sub_nonneg.mpr (by simpa using (div_le_iff₀ hc).mp h)

end Design
end OpenQuantumProblem15

end

/- OQP15.SpectrumTest -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace SpectrumTest

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def H (f : Equiv.Perm ι) (σ : ι → ι) (a b : ι → ℝ) :
    Matrix ι ι ℂ := fun i j =>
  (if f i = j then (a i:ℂ) else 0) + (if f (σ i) = j then (b i:ℂ) else 0)

theorem left (f : Equiv.Perm ι) (σ : ι → ι) (a b : ι → ℝ)
    (R : Matrix ι ι ℂ) (i j : ι) :
    (H f σ a b * R) i j = (a i:ℂ)*R (f i) j + (b i:ℂ)*R (f (σ i)) j := by
  simp [Matrix.mul_apply,H,add_mul,ite_mul,Finset.sum_add_distrib]

theorem right (f : Equiv.Perm ι) (σ : ι → ι) (a b : ι → ℝ)
    (R : Matrix ι ι ℂ) (i j : ι) :
    (R * star (H f σ a b)) i j = R i (f j)*(a j:ℂ) + R i (f (σ j))*(b j:ℂ) := by
  simp [Matrix.mul_apply,Matrix.star_apply,H,mul_add,mul_ite,Finset.sum_add_distrib,
    apply_ite (star : ℂ → ℂ)]

theorem orthogonal (f : Equiv.Perm ι) (σ : ι → ι) (a b : ι → ℝ)
    (hi : Function.Involutive σ) (hdiag : ∀ i, a i^2 + b i^2 = 1)
    (hfix : ∀ i, σ i = i → b i = 0)
    (hoff : ∀ i, σ i ≠ i → a i*b (σ i)+b i*a (σ i) = 0) :
    H f σ a b ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff]
  ext i j : 2
  rw [right]
  by_cases h : i = j
  · subst j
    by_cases h' : σ i = i
    · have h0 := hfix i h'
      have h1 := hdiag i
      rw [h0] at h1
      simp [H,h0,← pow_two,← Complex.ofReal_pow]
      simpa using h1
    · simp [H,h',Ne.symm h',← pow_two,← Complex.ofReal_pow,← Complex.ofReal_add,hdiag]
  by_cases h' : σ i = j
  · subst j
    simp [H,h,Ne.symm h,hi i]
    exact_mod_cast (by linarith only [hoff i (Ne.symm h)] :
      b i*a (σ i) + a i*b (σ i) = 0)
  have he : i ≠ σ j := fun e => h' (by rw [e,hi j])
  simp [H,h,h',he,hi.injective.eq_iff]

noncomputable def q : ℝ := (Real.sqrt 2)⁻¹

theorem qsq : q^2 = 1/2 := by
  rw [q,inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),one_div]

theorem cross (f : Equiv.Perm ι) (σ : ι → ι) (a b : ι → ℝ)
    (R : Matrix ι ι ℂ) (i j : ι)
    (h : σ i = j) (h' : σ j = i)
    (ha : a i = q) (hc : a j = -q) (hb : b i = q) (hd : b j = q) :
    let T := H f σ a b * R * star (H f σ a b)
    T i j + T j i = R (f i) (f i) - R (f j) (f j) := by
  dsimp only
  simp only [right,left,h,h',ha,hb,hc,hd,Complex.ofReal_neg]
  have hq : (q:ℂ)^2 = 1/2 := by rw [← Complex.ofReal_pow,qsq]; norm_num
  linear_combination (2 * R (f i) (f i) - 2 * R (f j) (f j)) * hq

end SpectrumTest
end OpenQuantumProblem15

end

/- OQP15.SpectrumPairs -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace SpectrumTest

variable {n m : ℕ}

abbrev Id (n m : ℕ) := Fin n × Fin m

def flip (h : n ≤ m) (i : Id n m) : Id n m :=
  if hi : i.2.val < n then (⟨i.2.val,hi⟩,i.1.castLE h) else i

theorem flip_invol (h : n ≤ m) : Function.Involutive (flip h) := by
  rintro ⟨i,j⟩
  by_cases hj : j.val < n
  · simp [flip,hj,i.isLt]
  · simp [flip,hj]

def cell (h : n ≤ m) (i j : Fin n) : Id n m := (i,j.castLE h)

theorem flip_cell (h : n ≤ m) (i j : Fin n) : flip h (cell h i j) = cell h j i := by
  simp [flip,cell,j.isLt]

noncomputable def a (h : n ≤ m) (i : Id n m) : ℝ :=
  if flip h i = i then 1 else if i.1 < (flip h i).1 then q else -q

noncomputable def b (h : n ≤ m) (i : Id n m) : ℝ :=
  if flip h i = i then 0 else q

noncomputable def rotation (h : n ≤ m) (f : Equiv.Perm (Id n m)) : Matrix (Id n m) (Id n m) ℂ :=
  H f (flip h) (a h) (b h)

theorem unitary_rotation (h : n ≤ m) (f : Equiv.Perm (Id n m)) :
    rotation h f ∈ unitaryGroup _ ℂ := by
  apply orthogonal _ _ _ _ (flip_invol h)
  · intro i
    by_cases he : flip h i = i
    · simp [a,b,he]
    · unfold a b
      simp only [ite_eq_right he]
      split <;> norm_num [qsq]
  · intro i hi
    simp [b,hi]
  intro i hi
  have hn : i.1 ≠ (flip h i).1 := by
    obtain ⟨i,j⟩ := i
    by_cases hj : j.val < n
    · simp only [flip,hj,dite_eq_left] at hi ⊢
      intro he
      apply hi
      apply Prod.ext
      · exact he.symm
      · exact Fin.ext (congrArg (fun x : Fin n => x.val) he)
    · exact (hi (by simp [flip,hj])).elim
  rcases lt_or_gt_of_ne hn with hl|hl
  · simp [a,b,flip_invol h i,hi,Ne.symm hi,hl,not_lt.mpr hl.le]
  · simp [a,b,flip_invol h i,hi,Ne.symm hi,hl,not_lt.mpr hl.le]

theorem at_diag (h : n ≤ m) (f : Equiv.Perm (Id n m)) (R : PurityContact.State n m)
    (i : Fin n) : (rotation h f * R * star (rotation h f)) (cell h i i) (cell h i i) =
      R (f (cell h i i)) (f (cell h i i)) := by
  simp [rotation,right,left,a,b,flip_cell]

theorem at_pair (h : n ≤ m) (f : Equiv.Perm (Id n m)) (R : PurityContact.State n m)
    (i j : Fin n) (hij : i < j) :
    let T := rotation h f * R * star (rotation h f)
    T (cell h i j) (cell h j i) + T (cell h j i) (cell h i j) =
      R (f (cell h i j)) (f (cell h i j)) - R (f (cell h j i)) (f (cell h j i)) := by
  have hn : cell h i j ≠ cell h j i := fun e => hij.ne (congrArg Prod.fst e)
  apply cross f (flip h) (a h) (b h) R _ _ (flip_cell h i j) (flip_cell h j i)
  · simp [a,flip_cell,Ne.symm hn]
    exact fun hji => (hij.not_ge hji).elim
  · simp [a,flip_cell,hn]
    exact fun hji => (hij.asymm hji).elim
  · simp [b,flip_cell,Ne.symm hn]
  · simp [b,flip_cell,hn]

end SpectrumTest
end OpenQuantumProblem15

end

/- OQP15.SpectrumAPPT -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace SpectrumTest

variable {n m : ℕ}

theorem tri (F : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, F i j =
      (∑ i, F i i) + ∑ i, ∑ j, if i < j then F i j + F j i else 0 := by
  let G (i j : Fin n) := if i < j then F i j else 0
  let J (i j : Fin n) := if i < j then F j i else 0
  have he (i j : Fin n) : F i j = (if i = j then F i i else 0) + G i j + J j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [G,J,h,h.ne,not_lt.mpr h.le]
    · subst j; simp [G,J]
    · simp [G,J,h,Ne.symm h.ne,not_lt.mpr h.le]
  calc
    _ = ∑ i, ∑ j, ((if i = j then F i i else 0) + G i j + J j i) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => he i j
    _ = _ := by
      have hh (i j : Fin n) : (if i < j then F i j + F j i else 0) = G i j + J i j := by
        unfold G J; split <;> simp
      simp only [hh,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      rw [Finset.sum_comm (f:=fun i j => J j i),add_assoc]

theorem test (h : n ≤ m) (f : Equiv.Perm (Id n m)) (R : PurityContact.State n m)
    (ha : IsAbsolutelyPPT R) (u : Fin n → ℝ) :
    let d (i j : Fin n) := (R (f (cell h i j)) (f (cell h i j))).re
    (∑ i, ∑ j, if i < j then u i*u j*(d j i - d i j) else 0) ≤
      ∑ i, u i^2*d i i := by
  let T := rotation h f * R * star (rotation h f)
  let v : Id n m → ℂ := fun p => if p.1.castLE h = p.2 then (u p.1:ℂ) else 0
  have ht := (Complex.nonneg_iff.mp
    ((ha _ (unitary_rotation h f)).dotProduct_mulVec_nonneg v)).1
  let F (i j : Fin n) := u i*u j*(T (cell h i j) (cell h j i)).re
  have hh : 0 ≤ ∑ i, ∑ j, F i j := by
    change 0 ≤ (star v ⬝ᵥ (partialTranspose T).mulVec v).re at ht
    simp only [dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Pi.star_apply,v,partialTranspose,
      apply_ite (star : ℂ → ℂ),star_zero,Complex.star_def,Complex.conj_ofReal,ite_mul,
      zero_mul,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true] at ht
    simp [Complex.re_sum,Complex.mul_re] at ht
    convert ht using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold F cell
    ring
  rw [tri] at hh
  let d (i j : Fin n) := (R (f (cell h i j)) (f (cell h i j))).re
  have hd (i : Fin n) : F i i = u i^2*d i i := by
    unfold F T d
    rw [at_diag,pow_two]
  have he (i j : Fin n) :
      (if i < j then F i j + F j i else 0) =
      -(if i < j then u i*u j*(d j i - d i j) else 0) := by
    split
    · next hij =>
      have hp := congrArg Complex.re (at_pair h f R i j hij)
      change (T (cell h i j) (cell h j i) + T (cell h j i) (cell h i j)).re = _ at hp
      rw [Complex.add_re,Complex.sub_re] at hp
      unfold F d
      linear_combination u i * u j * hp
    · simp
  simp only [he,hd,Finset.sum_neg_distrib] at hh
  exact sub_nonneg.mp (by simpa only [sub_eq_add_neg] using hh)

end SpectrumTest
end OpenQuantumProblem15

end

/- OQP15.SpectrumTail -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace SpectrumTest

open Equiv
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem uniform (d : ι → ℝ) (i : ι) :
    ∑ e : Equiv.Perm ι, d (e i) =
      (Fintype.card (Equiv.Perm ι) : ℝ) * ((∑ j, d j) / Fintype.card ι) := by
  let : Nonempty ι := ⟨i⟩
  have he (j : ι) : ∑ e : Equiv.Perm ι, d (e j) = ∑ e : Equiv.Perm ι, d (e i) :=
    Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ fun e => by simp
  have h : (∑ e : Equiv.Perm ι, ∑ j, d (e j)) =
      (∑ j : ι, ∑ e : Equiv.Perm ι, d (e i)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => he j
  simp only [Equiv.sum_comp,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  have hp : (Fintype.card ι:ℝ) ≠ 0 := by positivity
  rw [← mul_div_assoc,eq_div_iff hp,mul_comm]
  exact h.symm

noncomputable def avg (S : Finset ι) (d : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ S then (∑ j ∈ S, d j) / S.card else d i

omit [Fintype ι] in
theorem average (S : Finset ι) (d : ι → ℝ) (i : ι) :
    ∑ e : Equiv.Perm ↥S, d (Equiv.Perm.ofSubtype (p:=fun j => j ∈ S) e i) =
      (Fintype.card (Equiv.Perm ↥S) : ℝ) * avg S d i := by
  by_cases hi : i ∈ S
  · simp only [Equiv.Perm.ofSubtype_apply_of_mem _ hi,avg,ite_eq_left hi]
    have h := uniform (fun j : ↥S => d j.val) ⟨i,hi⟩
    rw [Fintype.card_coe,← Finset.sum_subtype S (fun _ => Iff.rfl) d] at h
    exact h
  · simp [avg,hi,Equiv.Perm.ofSubtype_apply_of_not_mem _ hi]

variable {n m : ℕ}

theorem averaged_test (h : n ≤ m) (f : Equiv.Perm (Id n m)) (R : PurityContact.State n m)
    (ha : IsAbsolutelyPPT R) (u : Fin n → ℝ) (S : Finset (Id n m)) :
    let d (i j : Fin n) := avg S (fun l => (R l l).re) (f (cell h i j))
    (∑ i, ∑ j, if i < j then u i*u j*(d j i - d i j) else 0) ≤
      ∑ i, u i^2*d i i := by
  let P (e : Equiv.Perm ↥S) := f.trans (Equiv.Perm.ofSubtype (p:=fun j => j ∈ S) e)
  let d (e : Equiv.Perm ↥S) (i j : Fin n) := (R (P e (cell h i j)) (P e (cell h i j))).re
  let A (i j : Fin n) := avg S (fun l => (R l l).re) (f (cell h i j))
  let C := (Fintype.card (Equiv.Perm ↥S) : ℝ)
  have he (i j : Fin n) : ∑ e, d e i j = C * A i j :=
    average S (fun l => (R l l).re) (f (cell h i j))
  have base (e : Equiv.Perm ↥S) :
      (∑ i, ∑ j, if i < j then u i*u j*(d e j i - d e i j) else 0) ≤
        ∑ i, u i^2*d e i i := test h (P e) R ha u
  apply le_of_mul_le_mul_left _ (show 0 < C by unfold C; positivity)
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun e _ => base e
  rw [Finset.sum_comm,Finset.sum_comm (f:=fun e i => u i^2*d e i i)] at hh
  refine le_trans (le_of_eq ?_) (hh.trans (le_of_eq ?_))
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum,Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · simp only [ite_eq_left hij,← Finset.mul_sum,Finset.sum_sub_distrib,he]
      unfold A
      ring
    · simp [hij]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum,he]
    unfold A
    ring

end SpectrumTest
end OpenQuantumProblem15

end

/- OQP15.SpectrumIndex -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace SpectrumTest

def Q (p : ℕ) := p*(p-1)/2

theorem Q_succ (p : ℕ) : Q (p+1) = Q p + p := by
  cases p with
  | zero => rfl
  | succ p =>
    simp only [Q,Nat.add_sub_cancel]
    have he : (p+1+1)*(p+1) = (p+1)*p+2*(p+1) := by ring
    omega

theorem Q_mono : Monotone Q :=
  monotone_nat_of_le_succ (fun p => by rw [Q_succ]; omega)

theorem index_lt {i j p : ℕ} (hj : j < i) (hi : i < p) : Q i + j < Q p := by
  have hh := Q_mono (show i+1 ≤ p from hi)
  rw [Q_succ] at hh
  omega

theorem index_inj {i j k l : ℕ} (h : j < i) (g : l < k) (e : Q i + j = Q k + l) :
    i = k ∧ j = l := by
  rcases lt_trichotomy i k with hk|hk|hk
  · have := index_lt h hk
    omega
  · subst k; omega
  · have := index_lt g hk
    omega

theorem place {α β : Type} [Fintype β] {f g : α → β}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ π : Equiv.Perm β, ∀ i, π (f i) = g i := by
  classical
  let e := (Equiv.ofInjective f hf).symm.trans (Equiv.ofInjective g hg)
  refine ⟨e.extendSubtype,fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e (f i) ⟨i,rfl⟩]
  change ((e (Equiv.ofInjective f hf i)).val) = g i
  simp [e]

variable {n m p r : ℕ}

def slot (r : ℕ) (i j : ℕ) : ℕ :=
  if j < i then Q i+j else r+Q (j+1)+i

theorem slot_mono (h : Q p ≤ r) {i j : Fin p} :
    slot r i j < r + Q (p+1) := by
  unfold slot
  split
  · next hij =>
    have := index_lt hij i.isLt
    omega
  · next hij =>
    have := index_lt (show i.val < j.val+1 by omega) (show j.val+1 < p+1 by omega)
    omega

theorem slot_inj (h : Q p ≤ r) {i j k l : Fin p} (he : slot r i j = slot r k l) :
    i = k ∧ j = l := by
  unfold slot at he
  split at he <;> split at he
  · next h1 h2 =>
    obtain ⟨u,v⟩ := index_inj h1 h2 he
    exact ⟨Fin.ext u,Fin.ext v⟩
  · next h1 _ =>
    have := index_lt h1 i.isLt
    omega
  · next _ h2 =>
    have := index_lt h2 k.isLt
    omega
  · next h1 h2 =>
    have hh := index_inj (show i.val < j.val+1 by omega)
      (show k.val < l.val+1 by omega) (by omega)
    omega

theorem placement (h : n ≤ m) (hp : p ≤ n) (hq : Q p ≤ r)
    (v : ℕ → Id n m) (hv : Set.InjOn v (Set.Iio (r + Q (p+1)))) :
    ∃ f : Equiv.Perm (Id n m), ∀ i j : Fin p,
      f (cell h (i.castLE hp) (j.castLE hp)) = v (slot r i j) := by
  let F (z : Fin p × Fin p) := cell h (z.1.castLE hp) (z.2.castLE hp)
  let G (z : Fin p × Fin p) := v (slot r z.1 z.2)
  have hf : Function.Injective F := by
    rintro ⟨i,j⟩ ⟨k,l⟩ he
    exact Prod.ext (Fin.ext (congrArg (fun x : Id n m => x.1.val) he))
      (Fin.ext (congrArg (fun x : Id n m => x.2.val) he))
  have hg : Function.Injective G := by
    rintro ⟨i,j⟩ ⟨k,l⟩ he
    have hu := hv (slot_mono hq (i:=i) (j:=j)) (slot_mono hq (i:=k) (j:=l)) he
    obtain ⟨hi,hj⟩ := slot_inj hq hu
    exact Prod.ext hi hj
  obtain ⟨f,hh⟩ := place hf hg
  exact ⟨f,fun i j => hh (i,j)⟩

end SpectrumTest
end OpenQuantumProblem15

end

/- OQP15.SpectrumCut -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace SpectrumTest

variable {n m p r : ℕ}

noncomputable def lift (_h : p ≤ n) (u : Fin p → ℝ) (i : Fin n) : ℝ :=
  if hi : i.val < p then u ⟨i.val,hi⟩ else 0

theorem restrict_sum (h : p ≤ n) (u : Fin p → ℝ) (F : Fin n → ℝ → ℝ)
    (hz : ∀ i, F i 0 = 0) :
    ∑ i, F i (lift h u i) = ∑ i, F (i.castLE h) (u i) := by
  let e : Fin p ↪ Fin n := ⟨fun i => i.castLE h,fun i j he =>
    Fin.ext (congrArg (fun z : Fin n => z.val) he)⟩
  have he : ∑ i ∈ Finset.univ.map e, F i (lift h u i) = ∑ i, F i (lift h u i) := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro i _ hi
    have hh : ¬ i.val < p := fun hp =>
      hi (Finset.mem_map.mpr ⟨⟨i.val,hp⟩,Finset.mem_univ _,rfl⟩)
    simp [lift,hh,hz]
  rw [← he,Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ => by
    change F _ (lift h u (i.castLE h)) = _
    rw [lift,dite_eq_left (show (i.castLE h).val < p from i.isLt)]
    rfl

def Cut (p : ℕ) (d : ℕ → ℝ) (t : ℝ) : Prop :=
  ∀ u : Fin p → ℝ,
    (∑ i, ∑ j, if i < j then u i*u j*(d (Q j.val+i.val) - t) else 0) ≤
      ∑ i, u i^2*t

theorem cut (h : n ≤ m) (hp : p ≤ n) (hq : Q p ≤ r)
    (v : ℕ → Id n m) (hv : Set.InjOn v (Set.Iio (r + Q (p+1))))
    (R : PurityContact.State n m) (ha : IsAbsolutelyPPT R) (S : Finset (Id n m))
    (hs : ∀ i < r + Q (p+1), v i ∈ S ↔ r ≤ i) :
    Cut p (fun i => (R (v i) (v i)).re) ((∑ j ∈ S, (R j j).re) / S.card) := by
  obtain ⟨f,hf⟩ := placement h hp hq v hv
  let D (i j : Fin n) := avg S (fun l => (R l l).re) (f (cell h i j))
  let t := (∑ j ∈ S, (R j j).re) / (S.card:ℝ)
  have ht (i j : Fin p) (hij : i ≤ j) : D (i.castLE hp) (j.castLE hp) = t := by
    have he := (hs _ (slot_mono hq (i:=i) (j:=j))).mpr (by
      simp only [slot,ite_eq_right (not_lt.mpr (show i.val ≤ j.val from hij))]; omega)
    simp only [D,hf,avg,ite_eq_left he,t]
  have hd (i j : Fin p) (hij : i < j) : D (j.castLE hp) (i.castLE hp) =
      (R (v (Q j.val+i.val)) (v (Q j.val+i.val))).re := by
    have hh : ¬v (slot r j i) ∈ S := by
      rw [hs _ (slot_mono hq (i:=j) (j:=i))]
      simp only [slot,ite_eq_left (show i.val < j.val from hij)]
      exact not_le.mpr ((index_lt hij j.isLt).trans_le hq)
    simp only [D,hf,avg,ite_eq_right hh]
    simp only [slot,ite_eq_left (show i.val < j.val from hij)]
  intro u
  have hb := averaged_test h f R ha (lift hp u) S
  let F (i j : Fin n) (x y : ℝ) := if i < j then x*y*(D j i-D i j) else 0
  have he (i : Fin n) (x : ℝ) :
      ∑ j, F i j x (lift hp u j) = ∑ j, F i (j.castLE hp) x (u j) :=
    restrict_sum hp u (fun j y => F i j x y) (by simp [F])
  have he' := restrict_sum hp u (fun i x => ∑ j, F i j x (lift hp u j)) (by simp [F])
  have he'' := restrict_sum hp u (fun i x => x^2*D i i) (by simp)
  change (∑ i, ∑ j, F i j (lift hp u i) (lift hp u j)) ≤ ∑ i, (lift hp u i)^2*D i i at hb
  rw [he',he''] at hb
  simp only [he,ht _ _ le_rfl] at hb
  refine le_trans (le_of_eq ?_) hb
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold F
  by_cases hij : i < j
  · rw [ite_eq_left hij,ite_eq_left (show i.castLE hp < j.castLE hp from hij),hd _ _ hij,ht _ _ hij.le]
  · rw [ite_eq_right hij,ite_eq_right (show ¬i.castLE hp < j.castLE hp from hij)]

end SpectrumTest
end OpenQuantumProblem15

end

/- OQP15.SpectrumPrefix -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace SpectrumTest

open Finset
variable {n m p r : ℕ}

def Tests (r p : ℕ) (x : ℕ → ℝ) : Prop :=
  ∀ k ≤ p, ∀ π : Equiv.Perm ℕ, (∀ i, r ≤ i → π i = i) → ∀ u : Fin k → ℝ,
  (∑ i, ∑ j, if i < j then u i*u j*x (π (Q j.val+i.val)) else 0) ≤ ∑ i, u i^2

theorem shrink {d : ℕ → ℝ} {t : ℝ} (ht : 0 < t) (h : Cut p d t)
    (u : Fin p → ℝ) :
    (∑ i, ∑ j, if i < j then u i*u j*(d (Q j.val+i.val)/t-1) else 0) ≤ ∑ i, u i^2 := by
  apply le_of_mul_le_mul_right _ ht
  rw [sum_mul,sum_mul]
  refine le_trans (le_of_eq ?_) (h u)
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun j _ => ?_
  split
  · field_simp
  · simp

theorem perm_lt (π : Equiv.Perm ℕ) (h : ∀ i, r ≤ i → π i = i) {i : ℕ} (hi : i < r) :
    π i < r := by
  by_contra! h'
  have he := π.injective (h _ h')
  omega

theorem tests (h : n ≤ m) (hp : p ≤ n) (hq : Q p ≤ r) (htail : r+Q (p+1) ≤ n*m)
    (v : ℕ → Id n m) (hv : Set.InjOn v (Set.Iio (n*m)))
    (R : PurityContact.State n m) (ha : IsAbsolutelyPPT R) (S : Finset (Id n m))
    (hs : ∀ i < n*m, v i ∈ S ↔ r ≤ i) {t : ℝ}
    (ht : t = (∑ j ∈ S, (R j j).re) / S.card) (ht0 : 0 < t) :
    Tests r p (fun i => (R (v i) (v i)).re/t-1) := by
  intro k hk π hπ u
  have hq' := (Q_mono hk).trans hq
  have hd := (Nat.add_le_add_left (Q_mono (Nat.succ_le_succ hk)) r).trans htail
  have hh (i : ℕ) (hi : i < r + Q (k+1)) : π i < n*m := by
    rcases lt_or_ge i r with hl|hl
    · have := perm_lt π hπ hl
      omega
    · rw [hπ i hl]
      exact hi.trans_le hd
  have hin : Set.InjOn (v ∘ π) (Set.Iio (r + Q (k+1))) :=
    fun i hi j hj he => π.injective (hv (hh i hi) (hh j hj) he)
  have he (i : ℕ) (hi : i < r+Q (k+1)) : (v ∘ π) i ∈ S ↔ r ≤ i := by
    rw [Function.comp_apply,hs _ (hh i hi)]
    rcases lt_or_ge i r with hl|hl
    · have := perm_lt π hπ hl
      omega
    · rw [hπ _ hl]
  have hc := cut h (hk.trans hp) hq' _ hin R ha S he
  rw [← ht] at hc
  exact shrink ht0 hc u

theorem sum_pairs (x : ℕ → ℝ) (p : ℕ) :
    (∑ i : Fin p, ∑ j : Fin p, if i < j then x (Q j.val+i.val) else 0) =
      ∑ i ∈ range (Q p), x i := by
  rw [sum_comm]
  have aux (j : Fin p) :
      (∑ i : Fin p, if i < j then x (Q j.val+i.val) else 0) =
      ∑ i ∈ range j.val, x (Q j.val+i) := by
    have hh := Fin.sum_univ_eq_sum_range
      (fun i => if i < j.val then x (Q j.val+i) else 0) p
    rw [← sum_filter (s := range p)] at hh
    have hf : (range p).filter (fun i => i < j.val) = range j.val := by
      ext i
      simp only [mem_filter,mem_range]
      omega
    rw [hf] at hh
    exact hh
  simp only [aux]
  rw [Fin.sum_univ_eq_sum_range (fun j => ∑ i ∈ range j, x (Q j+i))]
  clear aux
  induction p with
  | zero => simp [Q]
  | succ p ih => rw [sum_range_succ,ih,Q_succ,sum_range_add]

theorem prefix_le {x : ℕ → ℝ} (h : Tests r p x) {k : ℕ} (hk : k ≤ p) :
    ∑ i ∈ range (Q k), x i ≤ (k:ℝ) := by
  have ht := h k hk (Equiv.refl _) (by simp) (fun _ => 1)
  simpa [sum_pairs] using ht

end SpectrumTest
end OpenQuantumProblem15

end
