module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.KondraBlocks

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Kondra
open PurityContact GurvitsBarnum.Contr
variable {n m : ℕ}

theorem cdiag_bdd {U : State n m} (hu : Uᴴ*U = 1) {d : Fin n × Fin m → ℝ}
    (hd : ∀ i, -1 ≤ d i ∧ d i ≤ 1) :
    Bdd 1 (cdiag U (fun i => (d i:ℂ))) := by
  apply bdd_of_psd zero_le_one
  rw [one_pow,one_smul,cdiag_conjTranspose,cdiag_mul hu,← cdiag_one hu,cdiag_sub]
  have hv (i) : 0 ≤ 1 - d i*d i := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hd i).2) (sub_nonneg.mpr (hd i).1)]
  have he : (1 : Fin n × Fin m → ℂ) - star (fun i => (d i:ℂ)) * (fun i => (d i:ℂ)) =
      fun i => ((1 - d i*d i : ℝ):ℂ) := by
    funext i
    simp
  rw [he]
  exact GurvitsBarnum.posSemidef_cdiag hv

theorem centered (hn : 2 ≤ n) {R : State n m} (hr : IsDensityMatrix R)
    (hx : Test R (((n:ℝ)+1)/(n-1))) :
    ∃ c : ℝ, 0 < c ∧ Bdd 1 (((n:ℝ):ℂ) • (1 : State n m) - (c:ℂ) • R) := by
  obtain ⟨U,d,hu,hU,he,hb,h,_,_⟩ := test_diagonal hr hx
  let c := ((n:ℝ)-1)/hu
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ)-1 := by linarith
  have hc : 0 < c := div_pos hp hb
  have hq : c * hu = (n:ℝ)-1 := div_mul_cancel₀ _ hb.ne'
  have hv (i) : -1 ≤ (n:ℝ)-c*d i ∧ (n:ℝ)-c*d i ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left (h i).2 hc.le
    have ha : c * (((n:ℝ)+1)/(n-1)*hu) = n+1 := by
      unfold c
      field_simp
    rw [ha] at hh
    constructor <;> linarith [mul_le_mul_of_nonneg_left (h i).1 hc.le]
  refine ⟨c,hc,?_⟩
  have hu' : Uᴴ*U = 1 := mem_unitaryGroup_iff'.mp hU
  change R = cdiag U (fun i => (d i:ℂ)) at he
  rw [he,← cdiag_one hu',cdiag_smul,cdiag_smul,cdiag_sub]
  have hh : ((n:ℝ):ℂ) • (1 : Fin n × Fin m → ℂ) - (c:ℂ) • (fun i => (d i:ℂ)) =
      fun i => (((n:ℝ)-c*d i:ℝ):ℂ) := by
    funext i
    simp
  rw [hh]
  exact cdiag_bdd hu' hv

theorem pairing_nonneg (hn : 2 ≤ n) (hm : 0 < m) {R W : State n m}
    (hr : IsDensityMatrix R) (hx : Test R (((n:ℝ)+1)/(n-1)))
    (hw : IsProductPositive W) : 0 ≤ (W*R).trace.re := by
  obtain ⟨c,hc,h⟩ := centered hn hr hx
  have hb := (dual_bound hm hw h).1
  rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,mul_one,trace_sub,trace_smul,
    trace_smul,Complex.sub_re,smul_eq_mul,smul_eq_mul,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul] at hb
  exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ c*(W*R).trace.re) hc

theorem closed_ratio (hn : 2 ≤ n) (hm : 0 < m) {R : State n m}
    (hr : IsDensityMatrix R) (hx : Test R (((n:ℝ)+1)/(n-1))) : IsSeparable R := by
  by_contra he
  obtain ⟨_,hw,_,hg⟩ := separate (by omega : 0 < n) hm hr he
  exact hg.not_ge (pairing_nonneg hn hm hr hx hw)

theorem absolute_ratio (hn : 2 ≤ n) (hm : 0 < m) {R : State n m}
    (hr : IsDensityMatrix R) (hx : Test R (((n:ℝ)+1)/(n-1))) : IsAbsolutelySeparable R := by
  intro U hu
  apply closed_ratio hn hm (Bridge.isDensityMatrix_conj hr hu)
  have he (v : Vec n m) : star (star U *ᵥ v) ⬝ᵥ (star U *ᵥ v) = star v ⬝ᵥ v := by
    rw [quad_conjTranspose_mul]
    change star v ⬝ᵥ ((star (star U) * star U) *ᵥ v) = _
    rw [star_star,mem_unitaryGroup_iff.mp hu,one_mulVec]
  have hv (v : Vec n m) :
      star v ⬝ᵥ (U*R*star U) *ᵥ v = star (star U *ᵥ v) ⬝ᵥ R *ᵥ (star U *ᵥ v) := by
    rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,star_mulVec]
    change star v ᵥ* U ⬝ᵥ _ = star v ᵥ* star (star U) ⬝ᵥ _
    rw [star_star]
  intro v w h1 h2
  rw [hv,hv]
  exact hx _ _ ((he v).trans h1) ((he w).trans h2)

end Kondra

end OpenQuantumProblem15
