module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.OrbitGroup
public import OQP15.NormalSchur

@[expose] public section

/- OQP15.OrbitBlocks -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitWeight
open RankTwo NormalStep PurityContact

noncomputable def blocks (A B : Factor) : State 2 3 :=
  fun i j => if i.1=j.1 then (if i.1=0 then A i.2 j.2 else B i.2 j.2) else 0

theorem block_act (A B : Factor) (x y : R3) :
    blocks A B *ᵥ pair x y = pair (A *ᵥ x) (B *ᵥ y) := by
  funext ⟨i,j⟩
  fin_cases i <;> simp [mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,blocks,pair]

theorem pair_dot (x y u v : R3) :
    star (pair x y) ⬝ᵥ pair u v = star x ⬝ᵥ u+star y ⬝ᵥ v := by
  simp [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,pair]

theorem blocks_pos {A B : Factor} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (blocks A B).PosSemidef := by
  apply posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext ⟨i,j⟩ ⟨k,l⟩ : 2
    fin_cases i <;> fin_cases k <;> simp [conjTranspose_apply,blocks]
    · exact ha.isHermitian.apply _ _
    · exact hb.isHermitian.apply _ _
  · intro v
    rw [← join_rows v,block_act,pair_dot]
    exact add_nonneg (ha.dotProduct_mulVec_nonneg _) (hb.dotProduct_mulVec_nonneg _)

theorem block_sub {A B : Factor} (ha : A.PosSemidef) (hb : B.PosSemidef)
    {u v y w : R3} (hu : A *ᵥ u=y) (hv : B *ᵥ v=w)
    (hh : val A u+val B v ≤ 1) :
    (blocks B A - Pair.dyad (pair w (-y))).PosSemidef := by
  have he : blocks B A *ᵥ pair v (-u) = pair w (-y) := by
    rw [block_act,Matrix.mulVec_neg,hu,hv]
  have hg : (1:ℝ)*(star (pair v (-u)) ⬝ᵥ pair w (-y)).re ≤ 1 := by
    rw [one_mul,pair_dot,star_neg,neg_dotProduct,dotProduct_neg,neg_neg,Complex.add_re,add_comm]
    unfold val at hh
    rwa [hu,hv] at hh
  simpa only [Complex.ofReal_one,one_smul,Pair.dyad] using
    scalar_outer (blocks_pos hb ha) he zero_le_one hg

noncomputable def residual (A B : Factor) (y w : R3) :=
  blocks A B + Pair.dyad (pair y w)

theorem transposed (A B : Factor) (y w : R3) :
    (partialTranspose (residual A B y w))ᵀ =
      blocks (A+(P y+P w)) (B+(P y+P w)) - Pair.dyad (pair w (-y)) := by
  ext ⟨i,j⟩ ⟨k,l⟩ : 2
  fin_cases i <;> fin_cases k <;>
    simp [partialTranspose,residual,blocks,P,Pair.dyad,pair,vecMulVec_apply] <;> ring

end OrbitWeight
end OpenQuantumProblem15

end

/- OQP15.OrbitResidual -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitWeight
open RankTwo NormalStep PurityContact

noncomputable def noise (E q p : ℝ) (x : V) (a : R2) :=
  costBlock (base E x 0 q) (q/p) (line x a)

noncomputable def upper (E p q : ℝ) (x y : V) (a b : R2) :=
  residual (noise E p q x b) (noise E q p x a) (line y a) (line y b)

theorem top_pt {E p q : ℝ} {x y : V} {a b : R2} {T : Factor}
    (ht : T=P (line y a)+P (line y b))
    (ha : (costBlock (base E x T q) (q/p) (line x a)).PosSemidef)
    (hb : (costBlock (base E x T p) (p/q) (line x b)).PosSemidef)
    {u v : R3}
    (hu : costBlock (base E x T q) (q/p) (line x a) *ᵥ u=line y a)
    (hv : costBlock (base E x T p) (p/q) (line x b) *ᵥ v=line y b)
    (hh : val (costBlock (base E x T q) (q/p) (line x a)) u+
      val (costBlock (base E x T p) (p/q) (line x b)) v ≤ 1) :
    IsPPT (upper E p q x y a b) := by
  have he (r s : ℝ) (i : R2) : noise E r s x i+T=costBlock (base E x T r) (r/s) (line x i) := by
    unfold noise costBlock base
    abel
  have hg := block_sub ha hb hu hv hh
  have hp := transposed (noise E p q x b) (noise E q p x a) (line y a) (line y b)
  rw [← ht,he,he] at hp
  rw [← hp] at hg
  unfold IsPPT upper
  simpa only [transpose_transpose] using hg.transpose

theorem base_mono (E : ℝ) (x : V) (T : Factor) (v : R3) {q D : ℝ} (hh : q ≤ D) :
    val (base E x T D) v ≤ val (base E x T q) v := by
  have he (b : ℝ) : val (base E x T b) v=val (base E x T 0) v-b*‖star (last x) ⬝ᵥ v‖^2 := by
    rw [← cost_val]
    unfold base costBlock
    rw [Complex.ofReal_zero,zero_smul,sub_zero]
    congr 1
    abel
  rw [he D,he q]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right hh (sq_nonneg _)) _

end OrbitWeight
end OpenQuantumProblem15

end

/- OQP15.OrbitPaid -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitWeight
open RankTwo NormalStep PurityContact

theorem upper_ppt {C E : ℝ} {x y : V} {T : Factor}
    (hc : 0 < C) (h : Contact x y) (ha : Aligned x y)
    (hr : 0 < C^2-(1-tailMass x)*tailMass x-C*(1-tailMass x)/2)
    (hn : tailMass x < 1) (hg : C<E) (U : Basis2)
    (ht : T=P (line y (U.val 0))+P (line y (U.val 1)))
    (he : gain C x y (response E x T) (U.val 0) (U.val 1) =
      gain C x y (response E x T) (U.val 1) (U.val 0))
    (hs : Success (base E x T (high C x (U.val 0) (U.val 1)/C))
      (line x (U.val 0)) (line y (U.val 0)) (line x (U.val 1)) (line y (U.val 1))) :
    IsPPT (upper E (pay C x (U.val 0) (U.val 1)) (pay C x (U.val 1) (U.val 0))
      x y (U.val 0) (U.val 1)) := by
  obtain ⟨B,h₀,h₁⟩ := swap_basis U
  have hp := pay_positive hc h ha hr hn U
  have hq := pay_positive hc h ha hr hn B
  have hT : T.PosSemidef := by
    rw [ht]
    exact (posSemidef_vecMulVec_self_star _).add (posSemidef_vecMulVec_self_star _)
  obtain ⟨hA,hA'⟩ := base_pos hc h ha hr hn hT hg U
  obtain ⟨hB,hB'⟩ := base_pos hc h ha hr hn hT hg B
  rw [h₀,h₁] at hq hB hB'
  obtain ⟨u,hu,hu'⟩ := solve (y:=line y (U.val 0)) hp hq hA hA'
  obtain ⟨v,hv,hv'⟩ := solve (y:=line y (U.val 1)) hq hp hB hB'
  have hu'' : star (line x (U.val 0)) ⬝ᵥ u =
      ((pay C x (U.val 0) (U.val 1)/pay C x (U.val 1) (U.val 0):ℝ):ℂ)*
        gain C x y (response E x T) (U.val 0) (U.val 1) := hu'
  rw [he] at hu''
  have lim (W : Basis2) : pay C x (W.val 0) (W.val 1) ≤ high C x (W.val 0) (W.val 1)/C := by
    have hh := pay_positive hc h ha hr hn W
    have ht' := (theta_cts hc h ha hr 1).2 W
    have hv' : 0 < 1+theta C x (W.val 1) := by linarith
    unfold pay at hh ⊢
    exact div_le_self (by simpa only [zero_mul] using (le_div_iff₀ hv').mp hh.le) (by linarith)
  have hl := lim B
  rw [h₀,h₁,high_swap] at hl
  apply top_pt ht hA'.posSemidef hB'.posSemidef hu hv
  exact group_pair hp hq hs (base_mono _ _ _ _ hl) (base_mono _ _ _ _ (lim U)) hu hv hu'' hv'

end OrbitWeight
end OpenQuantumProblem15

end

/- OQP15.OrbitTransfer -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitWeight
open RankTwo NormalStep PurityContact

noncomputable def total (y : V) := P (zeroRow y)+P (oneRow y)

theorem rotated_total (U : Basis2) (y : V) :
    total y=P (line y (U.val 0))+P (line y (U.val 1)) := by
  ext i j : 2
  let w (j : Fin 3) : R2 := ![y (0,j),y (1,j)]
  have he := Schmidt.isometry U.property (w j) (w i)
  have hh (i : Fin 3) (a : Fin 2) : (U.val *ᵥ w i) a = line y (U.val a) i := by
    simp [mulVec,dotProduct,Fin.sum_univ_succ,line,w]
  simp [dotProduct,Fin.sum_univ_succ,hh] at he
  simpa [w,Complex.star_def,mul_comm,P,total,zeroRow,oneRow,line,vecMulVec_apply] using he.symm

theorem upper_pos {C E : ℝ} {x y : V}
    (hc : 0 < C) (h : Contact x y) (ha : Aligned x y)
    (hr : 0 < C^2-(1-tailMass x)*tailMass x-C*(1-tailMass x)/2)
    (hn : tailMass x < 1) (hg : C<E) (U : Basis2) :
    (upper E (pay C x (U.val 0) (U.val 1)) (pay C x (U.val 1) (U.val 0))
      x y (U.val 0) (U.val 1)).PosSemidef := by
  obtain ⟨B,h₀,h₁⟩ := swap_basis U
  have hh := (base_pos hc h ha hr hn (T:=0) PosSemidef.zero hg B).2
  rw [h₀,h₁] at hh
  exact (blocks_pos hh.posSemidef
    (base_pos hc h ha hr hn (T:=0) PosSemidef.zero hg U).2.posSemidef).add
      (posSemidef_vecMulVec_self_star _)

theorem chosen {C E : ℝ} {x y : V}
    (hc : 0 < C) (h : Contact x y) (ha : Aligned x y)
    (hr : 0 < C^2-(1-tailMass x)*tailMass x-C*(1-tailMass x)/2)
    (hn : tailMass x < 1) (hg : C<E) :
    ∃ U : Basis2,
                   let a := U.val 0
                   let b := U.val 1
                   let R := upper E (pay C x a b) (pay C x b a) x y a b
                   R.PosSemidef ∧
                   (Success (base E x (total y) (high C x a b/C))
                     (line x a) (line y a) (line x b) (line y b) → IsPPT R) := by
  have ht : (total y).PosSemidef :=
    (posSemidef_vecMulVec_self_star _).add (posSemidef_vecMulVec_self_star _)
  obtain ⟨U,he⟩ := matched hc h ha hr hn ht hg
  exact ⟨U,upper_pos hc h ha hr hn hg U,upper_ppt hc h ha hr hn hg U (rotated_total U y) he⟩

end OrbitWeight
end OpenQuantumProblem15

end
