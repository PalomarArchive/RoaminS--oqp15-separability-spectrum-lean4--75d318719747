module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.SchmidtRayleigh

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Schmidt
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra
variable {n m : ℕ} {R H : State n m} {v : Vec n m}

open GurvitsBarnum.Contr
variable {a b : ℝ} {W : State n m}

theorem dual_interval (hn : 2 ≤ n) (hm : 0 < m) (hr : R.IsHermitian)
    (h : BoundedEigen R a b) (hw : IsProductPositive W) (hp : 0 < b)
    (hs : ((n:ℝ)-1)*a < ((n:ℝ)+1)*b) :
    ∃ ε : ℝ, 0 < ε ∧ ε*W.trace.re ≤ (W*R).trace.re := by
  let ε := min (b/2) ((((n:ℝ)+1)*b - ((n:ℝ)-1)*a)/2)
  have he : 0 < ε := lt_min (by linarith) (by linarith)
  have hh : ε ≤ b/2 := min_le_left _ _
  have hx : ε ≤ (((n:ℝ)+1)*b - ((n:ℝ)-1)*a)/2 := min_le_right _ _
  have ht : 0 < b-ε := by linarith
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  let c := ((n:ℝ)-1)/(b-ε)
  have hc : 0 < c := div_pos (by linarith) ht
  have hl : c*(b-ε) = (n:ℝ)-1 := div_mul_cancel₀ _ ht.ne'
  have hu : c*(a-ε) ≤ (n:ℝ)+1 := by
    unfold c
    rw [div_mul_eq_mul_div,div_le_iff₀ ht]
    linarith
  obtain ⟨U,t,hU,hr',hd⟩ := spectral_columns hr
  have hb (i) : -1 ≤ (n:ℝ)+c*ε-c*t i ∧ (n:ℝ)+c*ε-c*t i ≤ 1 := by
    obtain ⟨x,hw,hv⟩ := hd i
    obtain ⟨h1,h2⟩ := h _ x hw hv
    constructor <;> linarith [mul_le_mul_of_nonneg_left h1 hc.le,
      mul_le_mul_of_nonneg_left h2 hc.le]
  have hg : Bdd 1 ((((n:ℝ)+c*ε:ℝ):ℂ) • (1 : State n m) - (c:ℂ) • R) := by
    rw [hr',← cdiag_one hU,cdiag_smul,cdiag_smul,cdiag_sub]
    have hz : (((n:ℝ)+c*ε:ℝ):ℂ) • (1 : Fin n × Fin m → ℂ) - (c:ℂ) •
        (fun i => (t i:ℂ)) = fun i => (((n:ℝ)+c*ε-c*t i:ℝ):ℂ) := by
      funext i
      simp
    rw [hz]
    exact cdiag_bdd hU hb
  have hq := (dual_bound hm hw hg).1
  rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,mul_one,trace_sub,trace_smul,
    trace_smul,Complex.sub_re,smul_eq_mul,smul_eq_mul,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul] at hq
  exact ⟨ε,he,le_of_mul_le_mul_left (by linarith) hc⟩

end Schmidt

end OpenQuantumProblem15
