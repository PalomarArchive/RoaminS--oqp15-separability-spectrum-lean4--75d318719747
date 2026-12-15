module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanStrictBranch

@[expose] public section

namespace OpenQuantumProblem15

namespace Fan
open OrbitSOS

theorem terminal_contact {X Y Z C ξ ξ' τ μ μ₁ ν f F d α : ℝ}
    (o : Obstacle X Y Z C ξ τ μ f F d α)
    (hc : 0 < C) (hc2 : C^2=1/2)
    (ht : 0 ≤ τ) (ht' : τ ≤ 1/2) (hξ : 0 ≤ ξ)
    (hμ : 0 ≤ μ) (hcpl : X*ν=Y*μ) (hν : ν ≤ μ₁)
    (h : Terminal X Y Z ξ ξ' ν μ μ₁ τ) :
    X=1/2 ∧ μ₁=0 ∧ μ=0 ∧ τ=0 ∧ Z=0 := by
  obtain ⟨l,u,v,w,r,R,a,a',rad,n,N,t,T,A,B,b,_,_,he,_,hrad,hn,hN,htl,hT,hq⟩ := h
  have q := extract hq
  let e := q.bounds b
  let z := 1-X+val a-val n
  let D := den Z z
  let G := Z*((z+val n)*(1/2-z*X)/D)
  let m := val (minor l v w n)
  let x := Real.sqrt ((X-Z)*ν/(2*D))
  let β := Real.sqrt (val (colHi l u v w R a n T))
  have hC : val c ≤ C := by norm_num [val,c]; nlinarith
  have hC' : C ≤ val p := by norm_num [val,p]; nlinarith
  have hc' : 2*C^2=1 := by linarith
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hb : 0 ≤ β := Real.sqrt_nonneg _
  have hβ : β^2=val (colHi l u v w R a n T) := Real.sq_sqrt (val_nonneg _)
  have hz : 0 < z := e.bounds.1
  have hd : 0 < D := e.beta.2.2.1
  have hν' := (val_nonneg _).trans hn
  have hex : x^2=(X-Z)*ν/(2*D) :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (sub_nonneg.mpr b.hd) hν') (by positivity))
  have hj : z^2*(1/2+τ)*m*X/(D*val v) ≤ β^2 :=
    (e.col ht hT q.col).trans_eq hβ.symm
  have hdF := mul_nonneg o.d_nonneg o.F_nonneg
  have hD : d*F ≤ val rad := by
    have hh := radical b hrad
    rw [show (X-Z)*(1-X-Y+Z)*(Z*(Y-Z))=(d*F)^2 by
      rw [mul_pow,o.radical,o.mass];ring,Real.sqrt_sq hdF] at hh
    exact hh
  have hr := e.real_rhs (by nlinarith) hC hC' hc' o.radical o.mass hdF hD q.fac htl hT q.rhs_pos
  obtain ⟨y,hy,hy',hey⟩ := mixed_eta (e.z.trans_lt e.d) (val_pos q.lower) b.hv (val_nonneg _)
    hd (sub_pos.mpr e.d) o.col_nonneg hcpl hμ o.col_budget (e.minor hn hμ hcpl) hex hx
  have hv := fee_identity hz (val_nonneg n) hd e.beta.2.2.2 o.radical
  have hfee : (cross Z d z)^2 ≤ val (fee l u w r R a n)*G :=
    hv.trans_le (mul_le_mul_of_nonneg_right (e.fee_bound q.cost) ((val_nonneg _).trans e.gains.1))
  have hcase := decide_real q b htl hT ht' hn hN o.alpha hβ hex o.radical
    (le_refl ((cross Z d z)^2))
  rcases hcase with hs|⟨ha,h₀,hs⟩
  · exact (q.strict_branch b o hc' hC hC' hξ (by linarith only [he,hν])
      htl hn hN hy hy' hb hβ hr hey hj hex hs).elim
  · have hX : z*X < 1/2 := e.beta.2.2.2
    have hp := e.fac hC' q.fac
    change 0 < 2-C*(Y-Z)/D at hp
    change val (rhs l u v w r R a n rad t T) ≤ jointR X Y Z C F d τ z at hr
    have hη : ξ ≤ 1-X-μ₁ := by rw [ha,show val 0=0 by norm_num [val],add_zero] at he; exact he
    have hz' : z=1-X := by unfold z; rw [ha,h₀,show val 0=0 by norm_num [val],add_zero,sub_zero]
    unfold G at hfee
    unfold D at hd hp hey hj hex hfee
    rw [show val n=0 by rw [h₀]; norm_num [val],add_zero] at hfee
    rw [hz'] at hz hd hX hp hr hey hj hex hfee
    exact weak_contact o hc' hc.le ht b.hd hz hξ hη hX hd hp (val_pos q.rhs_pos) hr hy hy' hb
      (val_nonneg _) (val_pos q.lower) hey hj hs (val_nonneg _) hfee e.z e.y hν' hμ hν hcpl hex

end Fan
end OpenQuantumProblem15
