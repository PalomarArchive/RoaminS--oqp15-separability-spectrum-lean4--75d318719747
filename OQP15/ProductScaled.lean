module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.ProductData

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Maximal
open PurityContact Compress
variable {n m : ℕ}

theorem phi_scale (X : Vec n m) (a b) (z : ℝ) :
    phi ((z:ℂ) • X) a b = (z:ℂ) * phi X a b := by
  rw [phi,star_smul,smul_dotProduct,Complex.star_def,Complex.conj_ofReal,smul_eq_mul]
  rfl

theorem far_scale {i : Fin n} {j : Fin m} {X : Vec n m} (hx : Far i j X) (z : ℝ) :
    Far i j ((z:ℂ) • X) :=
  ⟨fun l => by simp [hx.1],fun k => by simp [hx.2]⟩

variable {i : Fin n} {j : Fin m} {W R H : State n m} {X T : Vec n m} {r z w : ℝ}

theorem scaled_beta (h : Data i j W R X T H r z w) (hw : IsProductPositive W)
    {a : Fin n → ℂ} {b : Fin m → ℂ} (ha : a i = 0) (hb : b j = 0)
    {α : ℂ} (hc : α ≠ 0) :
    2 * (star α / α * ((r:ℂ) * phi X a b * phi T a (star b))).re ≤
      (form H (Pair.prod (localVec i a α)
        (localVec j b (betaTest ((z:ℂ)*phi X a b) ((w:ℂ)*phi T a (star b)) α)))).re := by
  obtain ⟨q,hq,hqr,he⟩ := h.hscale
  have hh := beta_bound (far_scale h.hx z) (far_scale h.ht w) ha hb hc hw
  dsimp only at hh
  have ht : star α / α * ((z:ℂ) * phi X a b) * ((w:ℂ) * phi T a (star b)) =
      (q:ℂ) * (star α / α * ((r:ℂ) * phi X a b * phi T a (star b))) := by
    have hu : (z:ℂ) * w = (q:ℂ) * r := by exact_mod_cast hqr
    linear_combination star α / α * phi X a b * phi T a (star b) * hu
  rw [he,phi_scale,phi_scale,ht,Complex.re_ofReal_mul,form,smul_mulVec,dotProduct_smul,
    Complex.real_smul,Complex.re_ofReal_mul,mul_left_comm (2:ℝ)] at hh
  exact le_of_mul_le_mul_left hh hq

theorem scaled_alpha (h : Data i j W R X T H r z w) (hw : IsProductPositive W)
    {a : Fin n → ℂ} {b : Fin m → ℂ} (ha : a i = 0) (hb : b j = 0)
    {β : ℂ} (hc : β ≠ 0) :
    2 * (star β / β * ((r:ℂ) * phi X a b * star (phi T a (star b)))).re ≤
      (form H (Pair.prod
        (localVec i a (alphaTest ((z:ℂ)*phi X a b) ((w:ℂ)*phi T a (star b)) β))
        (localVec j b β))).re := by
  obtain ⟨q,hq,hqr,he⟩ := h.hscale
  have hh := alpha_bound (far_scale h.hx z) (far_scale h.ht w) ha hb hc hw
  dsimp only at hh
  have ht : star β / β * ((z:ℂ) * phi X a b) * star ((w:ℂ) * phi T a (star b)) =
      (q:ℂ) * (star β / β * ((r:ℂ) * phi X a b * star (phi T a (star b)))) := by
    have hu : (z:ℂ) * w = (q:ℂ) * r := by exact_mod_cast hqr
    rw [star_mul,show star (w:ℂ) = (w:ℂ) by simp]
    linear_combination star β / β * phi X a b * star (phi T a (star b)) * hu
  rw [he,phi_scale,phi_scale,ht,Complex.re_ofReal_mul,form,smul_mulVec,dotProduct_smul,
    Complex.real_smul,Complex.re_ofReal_mul,mul_left_comm (2:ℝ)] at hh
  exact le_of_mul_le_mul_left hh hq

end Maximal
end OpenQuantumProblem15
