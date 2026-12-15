module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.SchmidtIsometry
public import OQP15.KondraClosed

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Schmidt
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra
variable {n m : ℕ} {R H : State n m} {v : Vec n m}

open GurvitsBarnum.Contr
variable {a b : ℝ}

theorem spectral_columns (hr : R.IsHermitian) :
    ∃ (U : State n m) (t : Fin n × Fin m → ℝ), Uᴴ*U = 1 ∧
      R = cdiag U (fun i => (t i:ℂ)) ∧ ∀ i, ∃ x,
      star x ⬝ᵥ x = 1 ∧ Eigen R (t i) x := by
  obtain ⟨U,t,hu,he⟩ := exists_cdiag_of_isHermitian hr
  refine ⟨U,t,hu,he,fun i => ⟨fun j => U j i,?_,?_⟩⟩
  · have hh := col_pair U 1 i
    rwa [one_mulVec,mul_one,hu,one_apply_eq] at hh
  have hh : R*U = U*diagonal (fun i => (t i:ℂ)) := by
    rw [he,cdiag,Matrix.mul_assoc,hu,Matrix.mul_one]
  rw [Eigen]
  funext j
  change (R*U) j i = (t i:ℂ)*U j i
  rw [hh,mul_diagonal,mul_comm]

def BoundedEigen (R : State n m) (a b : ℝ) :=
  ∀ (d : ℝ) (x : Vec n m), star x ⬝ᵥ x = 1 → Eigen R d x → b ≤ d ∧ d ≤ a

theorem form_eigen {x : Vec n m} {d : ℝ} (hx : Eigen R d x) (hu : star x ⬝ᵥ x = 1) :
    (form R x).re = d := by
  rw [form,hx,dotProduct_smul,hu,smul_eq_mul,mul_one,Complex.ofReal_re]

theorem eigen_bounds (hr : R.IsHermitian) (h : BoundedEigen R a b)
    {x : Vec n m} (hu : star x ⬝ᵥ x = 1) : b ≤ (form R x).re ∧ (form R x).re ≤ a := by
  obtain ⟨U,t,hU,he,hx⟩ := spectral_columns hr
  have ht (i) : b ≤ t i ∧ t i ≤ a := by
    obtain ⟨w,hw,hv⟩ := hx i
    exact h _ w hw hv
  have hp : (R - (b:ℂ) • (1 : State n m)).PosSemidef := by
    rw [he,← cdiag_one hU,cdiag_smul,cdiag_sub]
    simpa [Pi.sub_def] using GurvitsBarnum.posSemidef_cdiag (W:=U) (a:=fun i => t i - b)
      (fun i => sub_nonneg.mpr (ht i).1)
  have hq : ((a:ℂ) • (1 : State n m) - R).PosSemidef := by
    rw [he,← cdiag_one hU,cdiag_smul,cdiag_sub]
    simpa [Pi.sub_def] using GurvitsBarnum.posSemidef_cdiag (W:=U) (a:=fun i => a - t i)
      (fun i => sub_nonneg.mpr (ht i).2)
  have hl := (Complex.nonneg_iff.mp (hp.dotProduct_mulVec_nonneg x)).1
  have hh := (Complex.nonneg_iff.mp (hq.dotProduct_mulVec_nonneg x)).1
  simp only [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,hu,
    smul_eq_mul,mul_one,Complex.sub_re,Complex.ofReal_re] at hl hh
  exact ⟨sub_nonneg.mp hl,sub_nonneg.mp hh⟩

end Schmidt

end OpenQuantumProblem15
