module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.PhaseMajor

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace RankThree
open GurvitsBarnum.Contr Finset

noncomputable def col (V : Big) (i : J) : Mat := fun a b => V (a,b) i

theorem col_trace {V : Big} (hv : Vᴴ * V = 1) (i j : J) :
    (col V i * (col V j)ᴴ).trace = if i = j then 1 else 0 := by
  have hh := congrArg (fun A : Big => A j i) hv
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,col,conjTranspose_apply,
    Fintype.sum_prod_type,Matrix.one_apply] at hh ⊢
  simpa only [mul_comm,eq_comm] using hh

theorem col_dot (V : Big) (i : J) (u w : I → ℂ) :
    star u ⬝ᵥ ((col V i)ᴴ *ᵥ w) = (Vᴴ *ᵥ (fun p => w p.1 * star (u p.2))) i := by
  simp only [Matrix.mulVec,dotProduct,col,conjTranspose_apply,Pi.star_apply,
    Fintype.sum_prod_type,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem vn_kr (u w : I → ℂ) :
    vn (fun p : J => w p.1 * star (u p.2))^2 = (vn u * vn w)^2 := by
  have hh : star (fun p : J => w p.1 * star (u p.2)) ⬝ᵥ
      (fun p => w p.1 * star (u p.2)) = (star w ⬝ᵥ w)*(star u ⬝ᵥ u) := by
    simp only [dotProduct,Fintype.sum_prod_type,Pi.star_apply,star_mul,star_star,
      Finset.sum_mul,Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [vn_sq,hh,star_dot_self_eq,star_dot_self_eq,← Complex.ofReal_mul,Complex.ofReal_re,
    mul_pow,mul_comm]

theorem cap_sum {V K : Big} {c : ℝ} {d : J → ℝ}
    (he : K = V * diagonal (fun i => (d i:ℂ)) * star V)
    (hw : IsProductPositive ((c:ℂ) • 1 - K)) (u w : I → ℂ) :
    ∑ i, d i * ‖star u ⬝ᵥ ((col V i)ᴴ *ᵥ w)‖^2 ≤ c*(vn u*vn w)^2 := by
  let v : J → ℂ := fun p => w p.1 * star (u p.2)
  let y := Vᴴ *ᵥ v
  have hq : star v ⬝ᵥ (K *ᵥ v) = ∑ i, ((d i * ‖y i‖^2:ℝ):ℂ) := by
    rw [he,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec]
    have hy : star v ᵥ* V = star y := by
      unfold y
      rw [star_mulVec,conjTranspose_conjTranspose]
    rw [hy]
    change star y ⬝ᵥ (diagonal (fun i => (d i:ℂ)) *ᵥ y) = _
    have ee : diagonal (fun i => (d i:ℂ)) *ᵥ y = fun i => (d i:ℂ) * y i := by
      funext i
      simp [Matrix.mulVec,dotProduct,diagonal_apply,ite_mul]
    rw [ee]
    simp only [dotProduct,Pi.star_apply,Complex.ofReal_mul,Complex.ofReal_pow]
    refine sum_congr rfl fun i _ => ?_
    rw [← Complex.mul_conj',Complex.star_def]
    ring
  have h := hw.2 w (star u)
  change 0 ≤ (star v ⬝ᵥ (((c:ℂ) • (1:Big) - K) *ᵥ v)).re at h
  rw [sub_mulVec,dotProduct_sub,smul_mulVec,one_mulVec,dotProduct_smul,
    star_dot_self_eq,hq] at h
  have hh : vn v^2 = (vn u*vn w)^2 := vn_kr u w
  simp only [hh,smul_eq_mul,← Complex.ofReal_mul,Complex.sub_re,Complex.ofReal_re,
    Complex.re_sum,sub_nonneg] at h
  simp only [col_dot]
  exact h

theorem build_frame {V K : Big} {c : ℝ} {d : J → ℝ}
    (hv : Vᴴ * V = 1) (he : K = V * diagonal (fun i => (d i:ℂ)) * star V)
    (hw : IsProductPositive ((c:ℂ) • 1 - K)) (hc : 0 < c) (hd : ∀ i, 0 ≤ d i)
    (f : I → J) (hf : Function.Injective f) :
    ∃ X : I → Mat, Frame X (fun i => d (f i)/c) := by
  let k := fun i => d (f i)/c
  have hk (i) : 0 ≤ k i := div_nonneg (hd _) hc.le
  let X := fun i => (Real.sqrt (k i):ℂ) • col V (f i)
  refine ⟨X,⟨?_,?_⟩⟩
  · intro i j
    simp only [X,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,trace_smul,
      smul_eq_mul,col_trace hv,hf.eq_iff]
    by_cases h : i=j
    · subst j
      simp [← pow_two,← Complex.ofReal_pow,Real.sq_sqrt (hk i),k]
    · simp [h]
  intro u w
  let L (a : J) := star u ⬝ᵥ ((col V a)ᴴ *ᵥ w)
  let Y (i : I) := star u ⬝ᵥ ((X i)ᴴ *ᵥ w)
  have heq : vn Y ^ 2 = ∑ i, k i * ‖L (f i)‖^2 := by
    have e : vn Y^2 = ∑ i, ‖Y i‖^2 := by
      rw [vn_sq,dotProduct_comm,← trace_vecMulVec,Bridge.trace_vecMulVec_self_star,
        Complex.ofReal_re]
    rw [e]
    refine sum_congr rfl fun i _ => ?_
    simp only [Y,X,conjTranspose_smul,Matrix.smul_mulVec,dotProduct_smul,
      smul_eq_mul,norm_mul,norm_star,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow,Real.sq_sqrt (hk i),L]
  have hs : ∑ i, d (f i)*‖L (f i)‖^2 ≤ ∑ j, d j*‖L j‖^2 := by
    rw [← sum_image (f:=fun a => d a * ‖L a‖^2) (s:=univ) hf.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
      mul_nonneg (hd i) (sq_nonneg _)
  apply le_of_sq_le_sq _ (mul_nonneg (vn_nonneg _) (vn_nonneg _))
  change vn Y^2 ≤ _
  rw [heq]
  simp only [k,div_mul_eq_mul_div,← Finset.sum_div]
  rw [div_le_iff₀ hc,mul_comm]
  exact hs.trans (cap_sum he hw u w)

end RankThree
end OpenQuantumProblem15
