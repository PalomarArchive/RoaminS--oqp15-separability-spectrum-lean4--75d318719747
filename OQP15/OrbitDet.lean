module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.RankTwoMinor

@[expose] public section

/- OQP15.OrbitAdj -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitWeight

theorem pair_square (a b c d : ℂ) (s r : ℝ) :
    let D := det2 a b c d
    ‖(s:ℂ)*a+(r:ℂ)*D*star d‖^2+‖(s:ℂ)*b-(r:ℂ)*D*star c‖^2 =
    s^2*(‖a‖^2+‖b‖^2)+(r^2*(‖c‖^2+‖d‖^2)+2*s*r)*‖D‖^2 := by
  dsimp only
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat,
    ← Complex.mul_conj',Complex.star_def,det2,map_add,map_mul,map_sub,
    Complex.conj_ofReal,starRingEnd_self_apply]
  ring

theorem polynomial_cap {t C : ℝ} (hc : 0 < C) (he : C^2=1/2) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t*(C+1-t)^2 ≤ (859/1000:ℝ)^2 := by
  have hh : C < 70711/100000 := by nlinarith
  have hu' : 0 ≤ C+1-t := by linarith
  have h : 0 ≤ (70711/100000+1-t*3)^2*(4*(70711/100000+1)-3*t) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have hl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu'
    (show C+1-t ≤ 70711/100000+1-t by linarith) 2) ht
  linarith only [h,hl]

theorem minor_cap (a b c d : ℂ) {C : ℝ} (hc : 0 < C) (he : C^2=1/2)
    (hu : ‖a‖^2+‖b‖^2+(‖c‖^2+‖d‖^2)=1) :
    ‖(C:ℂ)*a+det2 a b c d*star d‖ ≤ 859/1000 := by
  let t := ‖a‖^2+‖b‖^2
  have ht : 0 ≤ t := by unfold t; positivity
  have hs : ‖c‖^2+‖d‖^2=1-t := by unfold t; linarith
  have hb : ‖det2 a b c d‖^2 ≤ t*(1-t) := by
    rw [← hs]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (wedge a b c d)
  have hh := pair_square a b c d C 1
  simp only [Complex.ofReal_one,one_mul,one_pow,mul_one,hs] at hh
  have h₀ : t ≤ 1 := by linarith only [hs,sq_nonneg ‖c‖,sq_nonneg ‖d‖]
  apply le_of_sq_le_sq _ (by norm_num)
  apply le_trans _ (polynomial_cap hc he ht h₀)
  have hg := mul_le_mul_of_nonneg_left hb (show 0 ≤ 1-t+2*C by linarith)
  change _ + _ = C^2*t+_ at hh
  linarith only [hh,hg,sq_nonneg ‖(C:ℂ)*b-det2 a b c d*star c‖]

theorem adjusted (a b c d : ℂ) {t : ℝ}
    (hu : ‖a‖^2+‖b‖^2+(‖c‖^2+‖d‖^2)=1) (ht : t^2=1/4-‖det2 a b c d‖^2) :
    let D := det2 a b c d
    let s : ℝ := -2*‖D‖^2
    ‖(s:ℂ)*a+D*star d‖^2+‖(s:ℂ)*b-D*star c‖^2+
      (‖(s:ℂ)*c-D*star b‖^2+‖(s:ℂ)*d+D*star a‖^2)=(1-4*t^2)*t^2 := by
  let D := det2 a b c d
  let s : ℝ := -2*‖D‖^2
  have hh := pair_square a b c d s 1
  have hh' := pair_square c d a b s 1
  have he : det2 c d a b = -D := by unfold D det2; ring
  simp only [Complex.ofReal_one,one_mul,one_pow,mul_one] at hh hh'
  rw [he,norm_neg,neg_mul,neg_mul,sub_neg_eq_add,← sub_eq_add_neg] at hh'
  dsimp only
  rw [hh,hh',ht]
  unfold s D
  linear_combination (4*‖det2 a b c d‖^4+‖det2 a b c d‖^2)*hu

end OrbitWeight
end OpenQuantumProblem15

end

/- OQP15.OrbitCross -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitWeight

noncomputable def ip2 (a b c d : ℂ) := star a*c+star b*d
noncomputable def ip4 (a b c d i j k l : ℂ) := ip2 a b i j+ip2 c d k l

theorem estimate_two (a b c d : ℂ) :
    ‖ip2 a b c d‖^2 ≤ (‖a‖^2+‖b‖^2)*(‖c‖^2+‖d‖^2) :=
  (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (wedge a b c d)

theorem estimate_four (a b c d i j k l : ℂ) :
    ‖ip4 a b c d i j k l‖^2 ≤
      (‖a‖^2+‖b‖^2+(‖c‖^2+‖d‖^2))*(‖i‖^2+‖j‖^2+(‖k‖^2+‖l‖^2)) := by
  let A := ‖a‖^2+‖b‖^2
  let B := ‖c‖^2+‖d‖^2
  let D := ‖i‖^2+‖j‖^2
  let E := ‖k‖^2+‖l‖^2
  let x := ‖ip2 a b i j‖
  let y := ‖ip2 c d k l‖
  have hx : x^2 ≤ A*D := estimate_two _ _ _ _
  have hy : y^2 ≤ B*E := estimate_two _ _ _ _
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  have hxy : 2*x*y ≤ A*E+B*D := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [sq_nonneg (A*E-B*D),mul_le_mul hx hy (sq_nonneg _) (mul_nonneg hA hD)]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  change (x+y)^2 ≤ (A+B)*(D+E)
  linarith only [hx,hy,hxy]

noncomputable def corr (a b c d i j k l δ : ℂ) (C h : ℝ) :=
  let D := det2 i j k l
  ip4 (a+δ) b c d ((C:ℂ)*i+D*star l) (((C-h:ℝ):ℂ)*j-D*star k)
    ((C:ℂ)*k-D*star j) (((C-h:ℝ):ℂ)*l+D*star i)

theorem corr_expansion (a b c d i j k l δ : ℂ) (C h s : ℝ)
    (ho : ip4 a b c d i j k l=0) :
    let D := det2 i j k l
    corr a b c d i j k l δ C h =
      ip4 a b c d ((s:ℂ)*i+D*star l) ((s:ℂ)*j-D*star k)
        ((s:ℂ)*k-D*star j) ((s:ℂ)*l+D*star i) -
      (h:ℂ)*ip2 b d j l + star δ*((C:ℂ)*i+D*star l) := by
  simp only [corr,ip4,ip2,star_add,Complex.ofReal_sub] at ho ⊢
  linear_combination ((C:ℂ)-(s:ℂ))*ho

theorem corr_bound (a b c d i j k l δ : ℂ) {C h t : ℝ}
    (hc : 0 < C) (he : C^2=1/2) (ht : 0 ≤ t)
    (hs : ‖i‖^2+‖j‖^2+(‖k‖^2+‖l‖^2)=1)
    (hv : t^2=1/4-‖det2 i j k l‖^2)
    (ho : ip4 a b c d i j k l=0) :
    ‖corr a b c d i j k l δ C h‖ ≤
    Real.sqrt ((‖a‖^2+‖b‖^2+(‖c‖^2+‖d‖^2))*(1-4*t^2))*t+
      Real.sqrt (h^2*(‖b‖^2+‖d‖^2)*(1/2+t))+859/1000*‖δ‖ := by
  have hh : ‖j‖^2+‖l‖^2 ≤ 1/2+t := by
    have hg := wedge i k j l
    rw [show det2 i k j l=det2 i j k l by unfold det2; ring] at hg
    rw [show ‖i‖^2+‖k‖^2=1-(‖j‖^2+‖l‖^2) by linarith] at hg
    have h₀ : ‖j‖^2+‖l‖^2-1/2 ≤ t := le_of_sq_le_sq
      (by linarith only [hg,hv,sq_nonneg ‖star i*j+star k*l‖]) ht
    linarith
  let D := det2 i j k l
  let s : ℝ := -2*‖D‖^2
  rw [corr_expansion a b c d i j k l δ C h s ho]
  apply (norm_add_le _ _).trans
  refine add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_
  · apply le_of_sq_le_sq _ (by positivity)
    have h₀ : 0 ≤ 1-4*t^2 := by linarith only [hv,sq_nonneg ‖det2 i j k l‖]
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    apply (estimate_four _ _ _ _ _ _ _ _).trans
    rw [adjusted _ _ _ _ hs hv,mul_assoc]
  · apply Real.le_sqrt_of_sq_le
    rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((estimate_two b d j l).trans
      (mul_le_mul_of_nonneg_left hh (by positivity))) (sq_nonneg _)
  · rw [norm_mul,norm_star,mul_comm]
    exact mul_le_mul_of_nonneg_right (minor_cap i j k l hc he hs) (norm_nonneg _)

end OrbitWeight
end OpenQuantumProblem15

end

/- OQP15.OrbitDet -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitWeight

noncomputable def width (a b : ℂ) := ‖a‖^2+‖b‖^2

theorem wedge_charge (a b i j k l : ℂ) {t : ℝ} (ht : 0 ≤ t)
    (hs : width i j+width k l=1) (hv : t^2=1/4-‖det2 i j k l‖^2) :
    width (det2 a b i j) (det2 a b k l) ≤ (1/2+t)*width a b := by
  let A := width (det2 a b i j) (det2 a b k l)
  let B := width (ip2 a b i j) (ip2 a b k l)
  let N := width a b
  have he : A+B=N := by
    unfold A B N width ip2
    unfold width at hs
    linear_combination wedge a b i j + wedge a b k l+(‖a‖^2+‖b‖^2)*hs
  have hd : det2 (ip2 a b i j) (ip2 a b k l) (det2 a b i j) (det2 a b k l) =
      (N:ℂ)*det2 i j k l := by
    simp only [N,width,det2,ip2,Complex.ofReal_add,Complex.ofReal_pow,← Complex.mul_conj',
      Complex.star_def]
    ring
  have hh : N^2*‖det2 i j k l‖^2 ≤ B*A := by
    have hu := wedge (ip2 a b i j) (ip2 a b k l) (det2 a b i j) (det2 a b k l)
    rw [hd,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hu
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq hu
  have hn : 0 ≤ N := by unfold N width; positivity
  have hg : A-N/2 ≤ t*N := by
    apply le_of_sq_le_sq _ (mul_nonneg ht hn)
    linear_combination hh + A*he - N^2*hv
  change A ≤ (1/2+t)*N
  linarith only [hg]

noncomputable def adjRow (a b i j k l : ℂ) (C h : ℝ) :=
  C*width a b-h*‖b‖^2+width (det2 a b i j) (det2 a b k l)

noncomputable def adjTotal (a b c d i j k l δ : ℂ) (C h : ℝ) :=
  adjRow (a+δ) b i j k l C h+adjRow c d i j k l C h

theorem adj_bound (a b c d i j k l δ : ℂ) {C h F t : ℝ}
    (hc : 0 ≤ C) (ht : 0 ≤ t) (hF : 0 ≤ F) (hr : width a b+width c d=F^2)
    (hs : width i j+width k l=1) (hv : t^2=1/4-‖det2 i j k l‖^2) :
    adjTotal a b c d i j k l δ C h ≤
      (C+1/2+t)*(F+‖δ‖)^2-h*(‖b‖^2+‖d‖^2) := by
  have he : ‖a‖ ≤ F := by
    apply le_of_sq_le_sq _ hF
    unfold width at hr
    linarith only [hr,sq_nonneg ‖b‖,sq_nonneg ‖c‖,sq_nonneg ‖d‖]
  have hn : width (a+δ) b + width c d ≤ (F+‖δ‖)^2 := by
    unfold width at hr ⊢
    linarith only [hr,pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a δ) 2,
      mul_le_mul_of_nonneg_right he (norm_nonneg δ)]
  unfold adjTotal adjRow
  linarith only [wedge_charge (a+δ) b i j k l ht hs hv,wedge_charge c d i j k l ht hs hv,
    mul_le_mul_of_nonneg_left hn (show 0 ≤ C+1/2+t by positivity)]

noncomputable def determinant (i j k l : ℂ) (C h : ℝ) :=
  C*(C-h)+C-h*width j l+‖det2 i j k l‖^2

theorem det_lower (i j k l : ℂ) {t C h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h)
    (hs : width i j+width k l=1) (hv : t^2=1/4-‖det2 i j k l‖^2) :
    (C+1/2-h)*(C+1/2)-h*t-t^2 ≤ determinant i j k l C h := by
  have hu := wedge_charge 1 0 i j k l ht hs hv
  simp [width,det2] at hu
  unfold determinant width
  linarith only [hv,mul_le_mul_of_nonneg_left hu hh]

end OrbitWeight
end OpenQuantumProblem15

end
