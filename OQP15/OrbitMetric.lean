module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.OrbitGram
public import OQP15.RankTwoSides

@[expose] public section

/- OQP15.OrbitProject -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace OrbitWeight
open RankTwo

theorem residual_norm (i a z : ℂ) :
    ‖a-z*i‖^2=‖a‖^2+‖z‖^2*‖i‖^2-2*bil z (star i*a) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_pow,
    Complex.ofReal_ofNat,bil_cast,← Complex.mul_conj',Complex.star_def,map_sub,map_mul,
    starRingEnd_self_apply]
  ring

theorem project_four (a b c d i j k l u v w z : ℂ)
    (hu : width i j+width k l=1) (ho : ip4 a b c d i j k l=0) :
    ‖ip4 a b c d u v w z‖^2 ≤
      (width a b+width c d)*(width u v+width w z-‖ip4 i j k l u v w z‖^2) := by
  let L := ip4 i j k l u v w z
  have hh := estimate_four a b c d (u-L*i) (v-L*j) (w-L*k) (z-L*l)
  have he : ip4 a b c d (u-L*i) (v-L*j) (w-L*k) (z-L*l)=ip4 a b c d u v w z := by
    unfold ip4 ip2 at ho ⊢
    linear_combination -L*ho
  have hl : bil L (star i*u)+bil L (star j*v)+bil L (star k*w)+bil L (star l*z)=‖L‖^2 := by
    rw [← bil_self]
    conv_rhs => arg 2; unfold L ip4 ip2
    simp only [bil,mul_add,Complex.add_re,add_assoc]
  rw [he,residual_norm,residual_norm,residual_norm,residual_norm] at hh
  apply hh.trans_eq
  unfold width at hu ⊢
  congr 1
  change _= _-‖L‖^2
  linear_combination ‖L‖^2*hu-2*hl

noncomputable def leading (x : V) (u v : R3) :=
  ip4 (x (0,0)) (x (0,1)) (x (1,0)) (x (1,1)) (u 0) (u 1) (v 0) (v 1)
noncomputable def rest (y : V) (u v : R3) :=
  width (u 0) (u 1)+width (v 0) (v 1)-‖proj y u v‖^2

variable {x y : V}

theorem projection (h : Contact x y) (ha : Aligned x y) (u v : R3) :
    0 ≤ rest y u v ∧ ‖leading x u v‖^2 ≤ corner x*rest y u v ∧
    proj x u v = leading x u v+star (x (0,2))*u 2 := by
  have hf : width (x (0,0)) (x (0,1))+width (x (1,0)) (x (1,1))=corner x := by
    have hn := unit_sum h.frame.le
    rw [ha.2.1,ha.2.2,norm_zero] at hn
    simp only [width,corner,tailMass,trn,toe,Prod.swap_prod_mk]
    linarith only [hn]
  have ho : ip4 (x (0,0)) (x (0,1)) (x (1,0)) (x (1,1))
      (y (0,0)) (y (0,1)) (y (1,0)) (y (1,1)) = 0 := by
    have hn := h.frame.lr
    simp [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_succ,
      (ha.1 0).1,(ha.1 0).2,(ha.1 1).1,(ha.1 1).2,(ha.1 2).1] at hn
    exact hn
  have hy : proj y u v=leading y u v := by
    simp [proj,zeroRow,oneRow,dotProduct,Fin.sum_univ_succ,(ha.1 0).2,(ha.1 1).2,leading,ip4,ip2]
  unfold rest
  rw [hy,← hf]
  have hh := unit_y h ha
  refine ⟨sub_nonneg.mpr ?_,project_four _ _ _ _ _ _ _ _ _ _ _ _ hh ho,?_⟩
  · have hl := estimate_four (y (0,0)) (y (0,1)) (y (1,0)) (y (1,1)) (u 0) (u 1) (v 0) (v 1)
    unfold width at hh
    rw [hh,one_mul] at hl
    exact hl
  · simp [proj,zeroRow,oneRow,dotProduct,Fin.sum_univ_succ,ha.2.2,leading,ip4,ip2]
    ring

end OrbitWeight
end OpenQuantumProblem15

end

/- OQP15.OrbitWeighted -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace OrbitWeight
open RankTwo

theorem two_cost {a b k f t r s g : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (hg : 0 ≤ g) (hs : 0 < s) (h₀ : k ≤ 2*s)
    (he : g*(2*s-k)=f*s) (ha : a^2 ≤ f*r) (hb : b^2 ≤ k*t) :
    (a+b)^2/2 ≤ g*r+s*t := by
  rcases h₀.eq_or_lt with h|h
  · rw [h,sub_self,mul_zero] at he
    have hf := (mul_eq_zero.mp he.symm).resolve_right hs.ne'
    rw [hf,zero_mul] at ha
    have hp : a=0 := by nlinarith
    rw [hp,zero_add]
    rw [h] at hb
    linarith only [hb,mul_nonneg hg hr]
  have hm := sub_pos.mpr h
  have hx : 2*(2*s-k)*a*b ≤ k*a^2+(2*s-k)^2*t := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [sq_nonneg (k*a^2-(2*s-k)^2*t),
      mul_le_mul_of_nonneg_left hb (show 0 ≤ (2*s-k)^2*a^2 by positivity)]
  apply le_of_mul_le_mul_left _ hm
  linarith only [hx,mul_le_mul_of_nonneg_left ha hs.le,mul_le_mul_of_nonneg_left hb hm.le,
    congrArg (fun z : ℝ => r*z) he]

def Assigned (x : V) (g s : ℝ) :=
  0 ≤ g ∧ 0 < s ∧ ‖x (0,2)‖^2 ≤ 2*s ∧ g*(2*s-‖x (0,2)‖^2)=corner x*s

theorem paid_metric {x y : V} {g s : ℝ} (h : Contact x y) (ha : Aligned x y)
    (hp : Assigned x g s) (u v : R3) :
    ‖proj x u v‖^2/2+g*‖proj y u v‖^2 ≤ amount u g s+amount v g s := by
  obtain ⟨hr,hh,hx⟩ := projection h ha u v
  have hb : ‖star (x (0,2))*u 2‖^2 ≤ ‖x (0,2)‖^2*(‖u 2‖^2+‖v 2‖^2) := by
    rw [norm_mul,norm_star,mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
  have hc := two_cost (sq_nonneg _) (by positivity) hr hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hh hb
  have hl := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (leading x u v) (star (x (0,2))*u 2)) 2
  unfold rest at hc
  rw [hx]
  unfold amount
  linarith only [hc,hl]

end OrbitWeight
end OpenQuantumProblem15

end

/- OQP15.OrbitMetric -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace OrbitWeight
open RankTwo Filter Topology

variable {x y : V} {E D g s : ℝ}

theorem metric_test (h : Contact x y) (ha : Aligned x y)
    (hv : Valid x E D g s) (hp : Assigned x g s) (hg : g ≤ 1)
    (hm : 0 < margin y (E-g) (H x E D s) g) :
    Test x y E D := by
  intro u v
  let z := proj y u v
  let α := ((1-g:ℝ):ℂ)*z
  have hα : bil α (proj y u v)=(1-g)*‖z‖^2 := by
    change bil α z=_
    rw [← bil_self]
    unfold bil α
    rw [star_mul,show star ((1-g:ℝ):ℂ)=((1-g:ℝ):ℂ) by simp,
      mul_comm (star z) ((1-g:ℝ):ℂ),mul_assoc,Complex.re_ofReal_mul]
  have hβ : ‖α‖^2=(1-g)^2*‖z‖^2 := by
    rw [show α=((1-g:ℝ):ℂ)*z from rfl,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have ht := twin h ha hv u v α 0
  dsimp only at ht
  rw [hα,hβ] at ht
  have hz (w : ℂ) : bil 0 w=0 := by simp [bil]
  simp only [hz,add_zero,norm_zero,zero_pow (by norm_num : 2 ≠ 0),zero_mul,mul_zero] at ht
  have hd : 0 < detY y (E-g) (H x E D s) := minor_pos hv.mid hv.top (unit_y h ha)
  have he := mul_nonneg (mul_nonneg (sub_nonneg.mpr hg) hm.le) (sq_nonneg ‖z‖)
  unfold margin at he
  have hc : (1-g)*‖z‖^2 ≤ left x y E D g s u+left x y E D g s v := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [ht,he]
  unfold z left at hc
  change ‖proj y u v‖^2+‖proj x u v‖^2/2 ≤ _
  linarith only [hc,paid_metric h ha hp u v]

theorem metric_limit (h : Contact x y) (ha : Aligned x y) (hf : Stuck x y D)
    (hv : Valid x C₀ D g s) (hp : Assigned x g s) :
    margin y (C₀-g) (H x C₀ D s) g ≤ 0 := by
  by_contra! hbad
  have hg : g ≤ 1 := by nlinarith only [hv.mid,half]
  have ht : ∀ᶠ e in 𝓝 C₀, Test x y e D := by
    filter_upwards [near_valid hv,(ctMargin hv.bot y g).eventually (Ioi_mem_nhds hbad)]
      with e hv' hm
    exact metric_test h ha hv' hp hg hm
  obtain ⟨e,he,ht'⟩ := approach ht
  exact hf e he ht'

theorem metric_denied (h : Contact x y) (ha : Aligned x y) (hf : Stuck x y D)
    (hd : 0 ≤ D) (hp : Assigned x g s) {r : ℝ}
    (hv : g+r<C₀ → 0 < K x C₀ D s ∧ H x C₀ D s ≤ r) :
    Fan.Denied C₀ g r (spread y) := by
  intro hl
  obtain ⟨hk,hr⟩ := hv hl
  have hh : 0 ≤ H x C₀ D s := by unfold H; positivity
  have he := metric_limit h ha hf ⟨hk,by linarith,by linarith⟩ hp
  obtain ⟨ht,_,hs⟩ := spread_bounds h ha
  have hw := wedge_charge 1 0 _ _ _ _ ht (unit_y h ha) hs
  simp [width,det2] at hw
  have hg := hp.1
  have hu : 0 ≤ C₀-g/2+g*spread y := by linarith only [hl,hr,hh,hg,mul_nonneg hg ht]
  have hm := mul_le_mul_of_nonneg_left hr hu
  unfold margin detY determinant ySum area width at he
  unfold area at hs
  linarith only [he,half,hs,congrArg (fun z : ℝ => g*z) hs,hm,
    mul_le_mul_of_nonneg_left hw (mul_nonneg hg hh)]

end OrbitWeight
end OpenQuantumProblem15

end
