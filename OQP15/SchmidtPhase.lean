module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.SchmidtEntry
public import OQP15.Design

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Schmidt
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra
variable {n m : ℕ} {R H : State n m} {v : Vec n m}

variable {e : Fin n ↪ Fin m} {s : Fin n → ℝ} {x y : Vec n m} {d : ℝ} {i j k l : Fin n}

open Design
noncomputable def emb (e : Fin n ↪ Fin m) (b : Fin n → ℂ) (l : Fin m) :=
  ∑ j, if e j = l then b j else 0

theorem emb_in (e : Fin n ↪ Fin m) (b : Fin n → ℂ) (j) : emb e b (e j) = b j := by
  simp [emb]

theorem emb_out {l : Fin m} (hl : l ∉ Set.range e) (b : Fin n → ℂ) : emb e b l = 0 := by
  have hh (j) : e j ≠ l := fun he => hl ⟨j,he⟩
  simp [emb,hh]

theorem emb_sum (e : Fin n ↪ Fin m) (f : Fin m → ℂ) (hf : ∀ b, b ∉ Set.range e → f b = 0) :
    ∑ b, f b = ∑ j, f (e j) := by
  rw [← Finset.sum_image (f:=f) e.injective.injOn]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro b _ hb
  exact hf b fun ⟨j,hj⟩ => hb (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩)

noncomputable def wave (e : Fin n ↪ Fin m) (a b : Fin n → ℝ) (t : Labels (Fin n)) :=
  Pair.prod (fun i => (a i:ℂ) * z t i) (emb e (fun j => (b j:ℂ) * star (z t j)))

theorem wave_phi (e : Fin n ↪ Fin m) (s a b : Fin n → ℝ) (t : Labels (Fin n))
    (hz : ∑ i, s i * (a i*b i) = 0) : star (diagV e s) ⬝ᵥ wave e a b t = 0 := by
  have he (i) : wave e a b t (i,e i) = ((a i*b i:ℝ):ℂ) := by
    change (a i:ℂ)*z t i * emb e _ (e i) = _
    rw [emb_in,Complex.ofReal_mul,mul_mul_mul_comm,
      show z t i*star (z t i) = 1 from Design.unit _,mul_one]
  rw [← Complex.ofReal_zero,← hz,Complex.ofReal_sum]
  simp only [dotProduct,Fintype.sum_prod_type,Pi.star_apply,diagV,apply_ite (star : ℂ → ℂ),
    star_zero,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,he,
    Complex.star_def,Complex.conj_ofReal,Complex.ofReal_mul]

theorem wave_form (e : Fin n ↪ Fin m) (a b : Fin n → ℝ) (t : Labels (Fin n)) (H : State n m) :
    form H (wave e a b t) = ∑ i, ∑ j, ∑ k, ∑ l,
      star (wave e a b t (i,e j)) * (H (i,e j) (k,e l) * wave e a b t (k,e l)) := by
  simp only [form,mulVec,dotProduct,Fintype.sum_prod_type,Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [emb_sum e _ (by intro r hr; simp [wave,Pair.prod,emb_out hr])]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [emb_sum e _ (by intro r hr; simp [wave,Pair.prod,emb_out hr]),Finset.mul_sum]

end Schmidt

end OpenQuantumProblem15
