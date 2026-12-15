module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.Filter

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.Rigid
abbrev I3 := Fin 3
abbrev Ix := I3 × I3
abbrev Mat := Matrix Ix Ix ℂ
abbrev V := I3 → ℂ

noncomputable def L (H : Mat) (v w : Ix → ℂ) : ℂ :=
  star v ⬝ᵥ H.mulVec w

noncomputable def Q (H : Mat) (a b : V) : ℝ :=
  (L H (Pair.prod a b) (Pair.prod a b)).re

theorem flip (H : Mat) (hh : H.IsHermitian) (v w : Ix → ℂ) :
    L H v w = star (L H w v) := by
  simp only [L,dotProduct,mulVec,Pi.star_apply,Finset.mul_sum,star_sum,star_mul,star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show star (H i j) = H j i from hh.apply j i]
  ring

theorem tangent (H : Mat) (hh : H.IsHermitian) (v w : Ix → ℂ)
    (h0 : (L H v v).re = 0)
    (hp : ∀ t : ℂ, 0 ≤ (L H (v + t • w) (v + t • w)).re) :
    L H w v = 0 ∧ L H v w = 0 := by
  have E (t : ℂ) : L H (v + t • w) (v + t • w) =
      L H v v + t * L H v w + star t * L H w v + star t * t * L H w w := by
    simp only [L,star_add,star_smul,Matrix.mulVec_add,Matrix.mulVec_smul,add_dotProduct,
      dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    ring
  have aux (b a : ℝ) (p : ∀ r : ℝ, 0 ≤ 2*r*b+r^2*a) : b = 0 := by
    by_contra hb
    have hbp := sq_pos_of_ne_zero hb
    by_cases h : a = 0
    · have u := p (-b)
      rw [h] at u
      nlinarith
    have ha : 0 < a := lt_of_le_of_ne (by linarith [p 1,p (-1)]) (Ne.symm h)
    have u := mul_nonneg ha.le (p (-b/a))
    field_simp at u
    nlinarith
  have f := flip H hh v w
  have g : L H w v = 0 := by
    apply Complex.ext
    · apply aux _ (L H w w).re
      intro r
      have u := hp (r:ℂ)
      rw [E,f] at u
      simp [Complex.mul_re,Complex.mul_im,h0] at u
      linarith
    · apply aux _ (L H w w).re
      intro r
      have u := hp ((r:ℂ)*Complex.I)
      rw [E,f] at u
      simp [Complex.mul_re,Complex.mul_im,h0] at u
      linarith
  exact ⟨g,by rw [f,g,star_zero]⟩

def ContactZero (H : Mat) (a b : V) : Prop :=
  ∀ c : V,
    (L H (Pair.prod c b) (Pair.prod a b) = 0 ∧ L H (Pair.prod a b) (Pair.prod c b) = 0) ∧
    (L H (Pair.prod a c) (Pair.prod a b) = 0 ∧ L H (Pair.prod a b) (Pair.prod a c) = 0)

theorem at_zero {H : Mat} (h : IsProductPositive H) {a b : V} (hz : Q H a b = 0) :
    ContactZero H a b := by
  intro c
  constructor
  · apply tangent H h.1 _ _ hz
    intro t
    rw [show Pair.prod a b + t • Pair.prod c b = Pair.prod (a + t • c) b by
      ext i
      simp [Pair.prod,add_mul,mul_assoc]]
    exact h.2 _ _
  · apply tangent H h.1 _ _ hz
    intro t
    rw [show Pair.prod a b + t • Pair.prod a c = Pair.prod a (b + t • c) by
      ext i
      simp [Pair.prod,mul_add,mul_left_comm]]
    exact h.2 _ _

noncomputable def d (s : ℝ) (i : Ix) : ℂ := if i.1 = 0 then s else 1
noncomputable def scaled (s : ℝ) (W : Mat) : Mat :=
  fun i j => d s i * W i j * d s j

theorem scale_bp {W : Mat} (h : IsProductPositive W) (s : ℝ) :
    IsProductPositive (scaled s W) := by
  have hd (i : Ix) : star (d s i) = d s i := by by_cases hi : i.1 = 0 <;> simp [d,hi]
  constructor
  · rw [IsHermitian]
    ext i j
    simp only [conjTranspose_apply,scaled,star_mul,hd,
      show star (W j i) = W i j from h.1.apply i j]
    ring
  · intro a b
    change 0 ≤ Q (scaled s W) a b
    let x := fun i => d s (i,0) * a i
    suffices Q (scaled s W) a b = Q W x b by rw [this]; exact h.2 _ _
    unfold Q
    congr 1
    simp only [L,dotProduct,mulVec,Pi.star_apply,Finset.mul_sum,Pair.prod,x,scaled,
      star_mul,hd]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold d
    ring

end OpenQuantumProblem15.Rigid
