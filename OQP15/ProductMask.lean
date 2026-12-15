module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.ProductBounds

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Maximal
open PurityContact Compress
variable {n m : ℕ}

noncomputable def masked (W : State n m) (f : Fin n → ℂ) (g : Fin m → ℂ) : State n m :=
  fun i j => star (Pair.prod f g i) * W i j * Pair.prod f g j

theorem mask_L (W : State n m) (f g x y) :
    L (masked W f g) x y x y = L W (f*x) (g*y) (f*x) (g*y) := by
  simp only [L,masked,dotProduct,mulVec,Pi.star_apply,Pair.prod,Pi.mul_apply,star_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem masked_zero {W : State n m} (hw : W.IsHermitian) (hz : ∀ i, W i i = 0)
    (f : Fin n → ℂ) (g : Fin m → ℂ)
    (hp : ∀ x y, 0 ≤ (L W (f*x) (g*y) (f*x) (g*y)).re) : masked W f g = 0 := by
  have hh : (masked W f g).IsHermitian := by
    ext i j : 2
    simp only [masked,conjTranspose_apply,star_mul,star_star,hw.apply]
    ring
  have hb : IsProductPositive (masked W f g) :=
    ⟨hh,fun a b => show 0 ≤ (L (masked W f g) a b a b).re by rw [mask_L]; exact hp a b⟩
  have ht : (masked W f g).trace = 0 := by simp [Matrix.trace,Matrix.diag,masked,hz]
  have he := bp_frobenius_sq_le_trace_sq _ hb
  rw [Bridge.re_trace_mul_self hh,ht,Complex.zero_re,zero_pow (by decide : (2:ℕ) ≠ 0)] at he
  ext i j : 2
  have hi := Finset.single_le_sum (s:=Finset.univ)
    (f:=fun a => ∑ b, ‖masked W f g a b‖^2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hj := Finset.single_le_sum (s:=Finset.univ)
    (f:=fun b => ‖masked W f g i b‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  exact norm_eq_zero.mp (by nlinarith only [hj.trans (hi.trans he)])

noncomputable def mask (i : Fin n) (k : Fin n) : ℂ := if k = i then 0 else 1

theorem restore {i : Fin n} {a : Fin n → ℂ} (ha : a i = 0) : mask i * a = a := by
  ext k
  by_cases hk : k = i
  · subst k; simp [mask,ha]
  simp [mask,hk]

theorem subblock {W : State n m} (hw : W.IsHermitian) (hz : ∀ i, W i i = 0)
    {i : Fin n} {j : Fin m}
    (hp : ∀ (a : Fin n → ℂ) (b : Fin m → ℂ), a i = 0 → b j = 0 → 0 ≤ (L W a b a b).re)
    {a : Fin n → ℂ} {b : Fin m → ℂ} (ha : a i = 0) (hb : b j = 0) : L W a b a b = 0 := by
  have hh := masked_zero hw hz (mask i) (mask j)
    (fun x y => hp _ _ (by simp [mask]) (by simp [mask]))
  have he := mask_L W (mask i) (mask j) a b
  rw [hh,restore ha,restore hb] at he
  rw [← he,L,zero_mulVec,dotProduct_zero]

end Maximal
end OpenQuantumProblem15
