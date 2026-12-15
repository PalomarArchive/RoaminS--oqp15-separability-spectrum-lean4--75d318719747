module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.Chart

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Compress
open PurityContact

variable {n m : ℕ}

theorem det_rows {X Y : Type*} [Add X] (g f : X → Y → ℂ)
    (hg : ∀ a x y, g (a+x) y = g a y + g x y)
    (hf : ∀ a x y, f (a+x) y = f a y + f x y)
    (he : ∃ a c b d, g a b * g c d ≠ g a d * g c b)
    (h : ∀ x b y, g x b * f x y = g x y * f x b) :
    ∃ k : ℂ, ∀ x y, f x y = k * g x y := by
  obtain ⟨a,c,b,d,hne,hb⟩ : ∃ a c b d, g a b * g c d ≠ g a d * g c b ∧ g a b ≠ 0 := by
    obtain ⟨a,c,b,d,hh⟩ := he
    by_cases hz : g a b = 0
    · exact ⟨a,c,d,b,Ne.symm hh,fun e => hh (by rw [hz,e,zero_mul,zero_mul])⟩
    exact ⟨a,c,b,d,hh,hz⟩
  let k := f a b / g a b
  let r (x y) := f x y - k*g x y
  have hr (x z y) : r (x+z) y = r x y + r z y := by unfold r; rw [hf,hg]; ring
  have ha (y) : r a y = 0 := by
    unfold r k
    field_simp
    linear_combination h a b y
  have hh (x y) : g x b * r x y = g x y * r x b := by
    unfold r
    linear_combination h x b y
  have hu (x y) : g a b * r x y = g a y * r x b := by
    have H := hh (a+x) y
    rw [hg,hg,hr,hr,ha,ha] at H
    linear_combination H - hh x y
  let D (x) := g a b * g x d - g a d * g x b
  have hd (x) : r x b = 0 ∨ D x = 0 := by
    apply mul_eq_zero.mp
    unfold D
    linear_combination g x b * hu x d - g a b * hh x d
  have hz : ∀ x, r x b = 0 := by
    have aux := alternative (fun x => r x b = 0) (fun x => D x = 0)
      (by intro x y he hy; simpa only [hr,hy,add_zero] using he)
      (by
        intro x y he hx
        have hD : D (x+y) = D x + D y := by unfold D; rw [hg,hg]; ring
        simpa only [hD,hx,zero_add] using he) hd
    exact aux.resolve_right fun he => hne (sub_eq_zero.mp (he c))
  refine ⟨k,fun x y => sub_eq_zero.mp ?_⟩
  change r x y = 0
  apply mul_left_cancel₀ hb
  rw [hu,hz,mul_zero,mul_zero]

theorem phi_add (v : Vec n m) (x a y) :
    phi v (x+a) y = phi v x y + phi v a y := by
  simpa only [one_smul,one_mul] using phi_mix v x a y 1 1

theorem phi_axis (v : Vec n m) (i j) :
    phi v (axis i) (axis j) = star (v (i,j)) := by
  simp [phi,axis,Pair.prod,dotProduct,Fintype.sum_prod_type,Pi.single_apply,mul_ite]

theorem chart_span {v z : Vec n m} (hv : EntangledVector v) (hu : star v ⬝ᵥ v = 1)
    (hz : star z ⬝ᵥ v = 0) (h : ∀ x b y, star z ⬝ᵥ chart v x b y = 0) : z = 0 := by
  have he (x b y) : phi v x b * phi z x y = phi v x y * phi z x b := by
    have hc : chart v x b y = phi v x b • Pair.prod x y - phi v x y • Pair.prod x b := by
      ext i
      simp only [chart,skew,phi,Pi.sub_apply,Pair.prod,Pi.smul_apply,smul_eq_mul]
      ring
    have hh := h x b y
    rw [hc,dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hh
    exact sub_eq_zero.mp hh
  obtain ⟨k,hk⟩ := det_rows (phi v) (phi z) (phi_add v) (phi_add z) hv he
  have he' : star z = k • star v := by
    funext ⟨i,j⟩
    simpa only [phi_axis,Pi.star_apply,Pi.smul_apply,smul_eq_mul] using hk (axis i) (axis j)
  rw [he',smul_dotProduct,hu,smul_eq_mul,mul_one] at hz
  rw [hz,zero_smul] at he'
  exact star_eq_zero.mp he'

end Compress
end OpenQuantumProblem15
