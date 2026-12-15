module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.OrbitDet

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitWeight

noncomputable def bil (u v : ℂ) := (star u*v).re
noncomputable def form2 (a b : ℝ) (s u v : ℂ) :=
  a*‖u‖^2+b*‖v‖^2+2*bil u (s*v)

theorem bil_cast (a b : ℂ) : ((bil a b : ℝ):ℂ) =
    (star a*b+star b*a)/2 := by
  apply Complex.ext <;> simp [bil,Complex.mul_re,Complex.mul_im] <;> ring

theorem expand_form (a b : ℝ) (s u v : ℂ) :
    b*form2 a b s u v = (a*b-‖s‖^2)*‖u‖^2+‖(b:ℂ)*v+star s*u‖^2 := by
  unfold form2
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_ofNat,bil_cast,← Complex.mul_conj',Complex.star_def,
    map_add,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  ring

theorem dual_square (p u : ℂ) (d : ℝ) :
    0 ≤ d^2*‖u‖^2-2*d*bil p u+‖p‖^2 := by
  have he : d^2*‖u‖^2-2*d*bil p u+‖p‖^2 = ‖(d:ℂ)*u-p‖^2 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_ofNat,bil_cast,← Complex.mul_conj',Complex.star_def,
      map_sub,map_mul,Complex.conj_ofReal]
    ring
  rw [he]
  exact sq_nonneg _

theorem dual2 {a b d : ℝ} {s : ℂ} (hb : 0 < b) (hd : 0 < d)
    (he : d=a*b-‖s‖^2) (u v p q : ℂ) :
    d*(2*(bil p u+bil q v)-form2 a b s u v) ≤ form2 b a (-s) p q := by
  let z := (b:ℂ)*v+star s*u
  let t := (b:ℂ)*p-s*q
  have h₀ : b*(bil p u+bil q v)=bil t u+bil q z := by
    unfold t z
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_add,Complex.ofReal_mul,bil_cast,star_mul,star_add,star_sub,
      star_star,show star (b:ℂ)=(b:ℂ) by simp]
    ring
  have h₁ : b*form2 a b s u v = d*‖u‖^2+‖z‖^2 := by rw [he]; exact expand_form _ _ _ _ _
  have h₂ : b*form2 b a (-s) p q = d*‖q‖^2+‖t‖^2 := by
    have hh : form2 b a (-s) p q=form2 a b (-star s) q p := by
      unfold form2
      apply Complex.ofReal_injective
      simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,bil_cast,
        star_mul,star_neg,star_star]
      ring
    rw [hh,expand_form,norm_neg,norm_star,← he,star_neg,star_star,neg_mul,← sub_eq_add_neg]
  apply le_of_mul_le_mul_left _ hb
  linarith only [dual_square t u d,mul_nonneg hd.le (dual_square q z 1),
    congrArg (fun r : ℝ => d*r) h₀,congrArg (fun r : ℝ => d*r) h₁,h₂]

end OrbitWeight
end OpenQuantumProblem15
