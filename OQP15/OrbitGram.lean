module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.OrbitForm
public import OQP15.OrbitMix

@[expose] public section

/- OQP15.OrbitTwin -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace OrbitWeight
open RankTwo

noncomputable def target (x y : R3) (α β : ℂ) : R3 := fun i => α*y i+β*x i
noncomputable def proj (x : V) (u v : R3) :=
  star (zeroRow x) ⬝ᵥ u+star (oneRow x) ⬝ᵥ v
noncomputable def ySum (y : V) (a h : ℝ) :=
  a-h*width (y (0,1)) (y (1,1))+2*area y
noncomputable def xSum (x y : V) (δ : ℂ) (a h : ℝ) :=
  adjTotal (x (0,0)) (x (0,1)) (x (1,0)) (x (1,1))
    (y (0,0)) (y (0,1)) (y (1,0)) (y (1,1)) δ a h
noncomputable def xySum (x y : V) (δ : ℂ) (a h : ℝ) :=
  corr (x (0,0)) (x (0,1)) (x (1,0)) (x (1,1))
    (y (0,0)) (y (0,1)) (y (1,0)) (y (1,1)) δ a h
noncomputable def slip (x : V) (E D s : ℝ) := drift x E D s*x (0,2)

theorem target_pair (x y : V) (α β : ℂ) (u v : R3) :
    (star (target (zeroRow x) (zeroRow y) α β) ⬝ᵥ u).re+
    (star (target (oneRow x) (oneRow y) α β) ⬝ᵥ v).re =
    bil α (proj y u v)+bil β (proj x u v) := by
  rw [← Complex.add_re,bil,bil,← Complex.add_re]
  congr 1
  simp only [proj,dotProduct,Pi.star_apply,target,star_add,star_mul,Fin.sum_univ_succ]
  ring

variable {x y : V} {E D g s : ℝ}

theorem twin (h : Contact x y) (ha : Aligned x y)
    (hv : Valid x E D g s) (u v : R3) (α β : ℂ) :
    let a := E-g
    let r := H x E D s
    let δ := slip x E D s
    let Δ := detY y a r
    Δ*(2*(bil α (proj y u v)+bil β (proj x u v))-
        (left x y E D g s u+left x y E D g s v)) ≤
      ‖α‖^2*ySum y a r+‖β‖^2*(xSum x y δ a r+Δ*(‖x (0,2)‖^2/K x E D s))+
      2*bil β (xySum x y δ a r*α) := by
  let p := target (zeroRow x) (zeroRow y) α β
  let q := target (oneRow x) (oneRow y) α β
  have hp : p 2=β*x (0,2) := by simp [p,target,zeroRow,(ha.1 0).2]
  have hq : q 2=0 := by simp [q,target,oneRow,(ha.1 1).2,ha.2.2]
  have hr : p 0+drift x E D s*p 2=α*y (0,0)+β*(x (0,0)+slip x E D s) := by
    rw [hp]
    unfold p target zeroRow slip
    ring
  have ht := add_le_add (dual_row h ha hv u p) (dual_row h ha hv v q)
  dsimp only at ht ⊢
  rw [hr,hp,hq,mul_zero,add_zero,norm_zero,zero_pow (by norm_num : 2 ≠ 0),zero_div,
    mul_zero,add_zero,norm_mul,mul_pow,add_right_comm (charge _ _ _ _ _),← mul_add] at ht
  have hm := mix_pair (x (0,0)) (x (0,1)) (x (1,0)) (x (1,1)) _ _ _ _
    (slip x E D s) α β (E-g) (H x E D s) (unit_y h ha)
  unfold charge at ht
  rw [show p 1=α*y (0,1)+β*x (0,1) by rfl,show q 0=α*y (1,0)+β*x (1,0) by rfl,
    show q 1=α*y (1,1)+β*x (1,1) by rfl,hm] at ht
  rw [← target_pair]
  unfold ySum xSum xySum area
  refine le_of_eq_of_le ?_ (ht.trans_eq ?_)
  · unfold p q
    ring
  · ring

end OrbitWeight
end OpenQuantumProblem15

end

/- OQP15.OrbitPass -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace OrbitWeight
open RankTwo Filter Topology

noncomputable def margin (y : V) (a r g : ℝ) :=
  detY y a r-(1-g)*ySum y a r
noncomputable def remX (x y : V) (E D : ℝ) :=
  detY y E (H x E D 0)*(2-‖x (0,2)‖^2/K x E D 0)-
    xSum x y (slip x E D 0) E (H x E D 0)
noncomputable def remY (x y : V) (E D : ℝ) :=
  margin y E (H x E D 0) 0
noncomputable def remXY (x y : V) (E D : ℝ) :=
  xySum x y (slip x E D 0) E (H x E D 0)

def Stuck (x y : V) (D : ℝ) := ∀ e : ℝ, e < C₀ → ¬ Test x y e D

variable {x y : V} {D g s : ℝ}

theorem Stuck.mono {d : ℝ} (h : Stuck x y d) (hd : d ≤ D) : Stuck x y D := by
  intro e he ht
  apply h e he
  intro u v
  exact (ht u v).trans (add_le_add (base_mono _ _ _ _ hd) (base_mono _ _ _ _ hd))

theorem ctH (hb : 0 < K x C₀ D s) : ContinuousAt (fun e => H x e D s) C₀ := by
  unfold H
  exact continuousAt_const.add (continuousAt_const.div
    (by unfold K; fun_prop) hb.ne')

theorem near_valid (hv : Valid x C₀ D g s) :
    ∀ᶠ e in 𝓝 C₀, Valid x e D g s := by
  have hc : Continuous (fun e => K x e D s) := by unfold K; fun_prop
  have ht : Continuous (fun e : ℝ => e-g) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (Ioi_mem_nhds hv.bot),
    ht.continuousAt.eventually (Ioi_mem_nhds hv.mid),
    (ht.continuousAt.sub (ctH hv.bot)).eventually (Ioi_mem_nhds (sub_pos.mpr hv.top))]
    with e h₁ h₂ h₃
  exact ⟨h₁,h₂,sub_pos.mp h₃⟩

theorem ctMargin (hb : 0 < K x C₀ D s) (y : V) (g : ℝ) :
    ContinuousAt (fun e => margin y (e-g) (H x e D s) g) C₀ := by
  have hh := ctH hb
  unfold margin ySum detY determinant
  fun_prop

theorem ctRem (hb : 0 < K x C₀ D 0) (y : V) :
    ContinuousAt (fun e => remX x y e D) C₀ ∧
    ContinuousAt (fun e => remY x y e D) C₀ ∧
    ContinuousAt (fun e => remXY x y e D) C₀ := by
  have hh := ctH hb
  have hk : ContinuousAt (fun e => K x e D 0) C₀ := by unfold K; fun_prop
  have hd : ContinuousAt (fun e => slip x e D 0) C₀ :=
    (continuousAt_const.div (Complex.continuous_ofReal.continuousAt.comp hk)
      (Complex.ofReal_ne_zero.mpr hb.ne')).mul continuousAt_const
  refine ⟨?_,?_,?_⟩
  · unfold remX detY determinant xSum adjTotal adjRow width det2
    fun_prop (disch := exact hb.ne')
  · simpa only [sub_zero,remY] using ctMargin hb y 0
  · unfold remXY xySum corr ip4 ip2
    fun_prop

theorem approach {P : ℝ → Prop} (hp : ∀ᶠ e in 𝓝 C₀, P e) : ∃ e < C₀, P e := by
  have hh : ∀ᶠ e in 𝓝[<] C₀, e < C₀ ∧ P e := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hp] with e h₁ h₂
    exact ⟨h₁,h₂⟩
  exact hh.exists

end OrbitWeight
end OpenQuantumProblem15

end

/- OQP15.OrbitGram -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace OrbitWeight
open RankTwo Filter Topology

theorem bil_self (z : ℂ) : bil z z=‖z‖^2 := by
  rw [bil,Complex.star_def,mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem bil_cancel (z w : ℂ) : bil z w=bil w z := by
  apply Complex.ofReal_injective
  rw [bil_cast,bil_cast,add_comm]

theorem bil_bound {A R : ℝ} (α β z : ℂ) (hr : 0<R) (he : ‖z‖^2 ≤ R*A) :
    2*bil β (z*α) ≤ A*‖α‖^2+R*‖β‖^2 := by
  have hh := dual_square (z*α) β R
  rw [bil_cancel,norm_mul,mul_pow] at hh
  apply le_of_mul_le_mul_left _ hr
  linarith only [hh,mul_le_mul_of_nonneg_right he (sq_nonneg ‖α‖)]

variable {x y : V} {E D : ℝ}

theorem gram_test (h : Contact x y) (ha : Aligned x y)
    (hv : Valid x E D 0 0) (hr : 0 < remX x y E D)
    (he : ‖remXY x y E D‖^2 ≤ remX x y E D*remY x y E D) :
    Test x y E D := by
  intro u v
  let α := proj y u v
  let β := proj x u v/2
  have hβ : proj x u v=β+β := by unfold β; ring
  have hs : ‖proj x u v‖^2=4*‖β‖^2 := by
    rw [hβ,← two_mul,norm_mul,mul_pow,Complex.norm_ofNat]
    ring
  have hb : bil β (proj x u v)=2*‖β‖^2 := by
    rw [hβ,bil_cancel,bil_add,bil_self,two_mul]
  have hw := twin h ha hv u v α β
  dsimp only at hw
  rw [hb,show bil α (proj y u v)=‖α‖^2 from bil_self α] at hw
  simp only [sub_zero,left,amount,zero_mul,add_zero] at hw
  have hd : 0 < detY y E (H x E D 0) := by
    simpa only [sub_zero,detY] using minor_pos hv.mid hv.top (unit_y h ha)
  have hc := bil_bound α β _ hr he
  unfold remX remY margin remXY at hc
  change ‖α‖^2+‖proj x u v‖^2/2 ≤ _
  rw [hs]
  apply le_of_mul_le_mul_left _ hd
  linarith only [hw,hc]

theorem gram_limit (h : Contact x y) (ha : Aligned x y) (hf : Stuck x y D)
    (hv : Valid x C₀ D 0 0) (hr : 0 < remX x y C₀ D) :
    remX x y C₀ D*remY x y C₀ D ≤ ‖remXY x y C₀ D‖^2 := by
  by_contra! hbad
  obtain ⟨hu,hw,hz⟩ := ctRem hv.bot y
  have hh : ∀ᶠ e in 𝓝 C₀, Test x y e D := by
    filter_upwards [near_valid hv,hu.eventually (Ioi_mem_nhds hr),
      ((hu.mul hw).sub (hz.norm.pow 2)).eventually (Ioi_mem_nhds (sub_pos.mpr hbad))]
      with e hv' hr' h'
    exact gram_test h ha hv' hr' (sub_pos.mp h').le
  obtain ⟨e,he,ht⟩ := approach hh
  exact hf e he ht

end OrbitWeight
end OpenQuantumProblem15

end
