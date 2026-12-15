module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.SchmidtPhase
public import OQP15.SchmidtRectangle

@[expose] public section

/- OQP15.SchmidtMoment -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Schmidt
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra
variable {n m : ℕ} {R H : State n m} {v : Vec n m}

variable {e : Fin n ↪ Fin m} {s : Fin n → ℝ} {x y : Vec n m} {d : ℝ} {i j k l : Fin n}

open Design

noncomputable def term (H : State n m) (e : Fin n ↪ Fin m) (a b : Fin n → ℝ)
    (i j k l : Fin n) (t : Labels (Fin n)) :=
  star (wave e a b t (i,e j)) * (H (i,e j) (k,e l) * wave e a b t (k,e l))

noncomputable def scale (n : ℕ) := (Fintype.card (Labels (Fin n)) : ℝ)

theorem moment (H : State n m) (e : Fin n ↪ Fin m) (a b : Fin n → ℝ) (i j k l) :
    (∑ t, term H e a b i j k l t).re =
      (if j=i ∧ l=k then scale n * (a i*b i * (a k*b k) * coeff H e i k) else 0) +
      (if i≠j ∧ i=k ∧ j=l then scale n * (a i^2 * b j^2 * axis H e i j) else 0) := by
  let c := ((a i*b j*(a k*b l):ℝ):ℂ) * H (i,e j) (k,e l)
  have he (t) : term H e a b i j k l t = mon j i l k t * c := by
    simp only [term,wave,Pair.prod,emb_in,mon,c,Complex.ofReal_mul,star_mul,star_star,
      show ∀ y : ℝ, star (y:ℂ) = (y:ℂ) from fun y => by simp]
    ring
  simp only [he,← Finset.sum_mul,Design.flip]
  have hs : (Fintype.card (Labels (Fin n)):ℂ) = (scale n:ℂ) := by simp [scale]
  rw [hs]
  by_cases hj : j=i
  · subst j
    by_cases hl : l=k
    · subst l
      by_cases hi : i=k <;> simp [hi,c,coeff]
    by_cases hi : i=k
    · subst k
      simp [hl,Ne.symm hl]
    simp [hl,hi]
  by_cases hk : i=k
  · subst k
    by_cases hl : j=l
    · subst l
      simp [hj,Ne.symm hj,c,axis]
      ring_nf
      simp
    simp [hj,hl]
  simp [hj,hk]

end Schmidt

end OpenQuantumProblem15

end

/- OQP15.SchmidtAverage -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Schmidt
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra
variable {n m : ℕ} {R H : State n m} {v : Vec n m}

variable {e : Fin n ↪ Fin m} {s : Fin n → ℝ} {x y : Vec n m} {d : ℝ} {i j k l : Fin n}

open Design
noncomputable def off (H : State n m) (e : Fin n ↪ Fin m) (i j : Fin n) :=
  if i=j then 0 else axis H e i j

noncomputable def Q (M : Fin n → Fin n → ℝ) (u v : Fin n → ℝ) :=
  ∑ i, ∑ j, u i * v j * M i j

theorem row_moment (H : State n m) (e : Fin n ↪ Fin m) (a b : Fin n → ℝ) (i) :
    ∑ j, ∑ k, ∑ l, (∑ t, term H e a b i j k l t).re =
      scale n * ((∑ k, a i*b i*(a k*b k)*coeff H e i k) +
        ∑ j, a i^2*b j^2*off H e i j) := by
  simp only [moment,Finset.sum_add_distrib,mul_add,Finset.mul_sum]
  congr 1
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  apply Finset.sum_congr rfl
  intro j _
  by_cases hn : i=j
  · simp [hn,off]
  simp [hn,off,ite_and]

theorem average (H : State n m) (e : Fin n ↪ Fin m) (a b : Fin n → ℝ) :
    ∑ t, (form H (wave e a b t)).re =
      scale n * (Q (coeff H e) (a*b) (a*b) + Q (off H e) (a^2) (b^2)) := by
  have he (t) : form H (wave e a b t) = ∑ i, ∑ j, ∑ k, ∑ l, term H e a b i j k l t :=
    wave_form e a b t H
  rw [← Complex.re_sum]
  simp only [he]
  rw [Finset.sum_comm,Complex.re_sum,Q,Q,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.mul_apply,Pi.pow_apply]
  rw [← row_moment H e a b i,Finset.sum_comm,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm,Complex.re_sum]

def Valid (H : State n m) (e : Fin n ↪ Fin m) (s : Fin n → ℝ) :=
  ∀ a b, phi (diagV e s) a b = 0 → 0 ≤ (form H (Pair.prod a b)).re

theorem Valid.test (hp : Valid H e s) {a b : Fin n → ℝ} (hz : ∑ i, s i*(a i*b i) = 0) :
    0 ≤ Q (coeff H e) (a*b) (a*b) + Q (off H e) (a^2) (b^2) := by
  have ht : 0 < scale n := by unfold scale; positivity
  apply nonneg_of_mul_nonneg_right _ ht
  rw [← average]
  exact Finset.sum_nonneg fun t _ => hp _ _ (wave_phi e s a b t hz)

end Schmidt

end OpenQuantumProblem15

end

/- OQP15.SchmidtBilinear -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Schmidt
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra
variable {n m : ℕ} {R H : State n m} {v : Vec n m}

variable {e : Fin n ↪ Fin m} {s : Fin n → ℝ} {x y : Vec n m} {d : ℝ} {i j k l : Fin n}

abbrev Row (n : ℕ) := Fin n → ℝ
abbrev MatR (n : ℕ) := Fin n → Fin n → ℝ

theorem Q_left (M : MatR n) (u v w : Row n) (a : ℝ) :
    Q M (u + a • v) w = Q M u w + a * Q M v w := by
  simp only [Q,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,Finset.sum_add_distrib,
    Finset.mul_sum,mul_assoc]

theorem Q_symm {M : MatR n} (hs : ∀ i j, M i j = M j i) (u v : Row n) :
    Q M u v = Q M v u := by
  unfold Q
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
    rw [hs i j,mul_comm (u i)]

theorem Q_radical {M : MatR n} (hs : ∀ i j, M i j = M j i) (hp : ∀ u, 0 ≤ Q M u u)
    {w} (hz : Q M w w = 0) (u) : Q M u w = 0 := by
  have hh : Q M u w + Q M u w = 0 := by
    apply OrbitVariation.slope (u:=Q M u u)
    intro t
    have hc := hp (u + t • w)
    rw [Q_left,Q_symm hs u,Q_symm hs w,Q_left,Q_left,hz,Q_symm hs w u] at hc
    linarith
  linarith

noncomputable def pairR (i j : Fin n) (x y : ℝ) : Row n :=
  fun k => (if k=i then x else 0) + (if k=j then y else 0)

theorem Q_pair (M : MatR n) (u : Row n) (i j) (x y : ℝ) :
    Q M u (pairR i j x y) = ∑ k, (u k*x*M k i + u k*y*M k j) := by
  unfold Q
  apply Finset.sum_congr rfl
  intro k _
  simp [pairR,mul_add,add_mul,mul_ite,ite_mul,Finset.sum_add_distrib]

theorem Q_pair_pair (M : MatR n) (i j) (x y : ℝ) :
    Q M (pairR i j x y) (pairR i j x y) =
      x^2*M i i + x*y*M i j + y*x*M j i + y^2*M j j := by
  rw [Q_pair]
  simp [pairR,add_mul,ite_mul,Finset.sum_add_distrib]
  ring

theorem Q_single (M : MatR n) (i) (u : Row n) :
    Q M (Pi.single i 1) u = ∑ j, u j * M i j := by
  simp [Q,Pi.single_apply,ite_mul,Finset.sum_ite_irrel]

theorem Q_single_pair (M : MatR n) (k i j) (x y) :
    Q M (Pi.single k 1) (pairR i j x y) = x*M k i + y*M k j := by
  rw [Q_single]
  simp [pairR,add_mul,ite_mul,Finset.sum_add_distrib]

end Schmidt

end OpenQuantumProblem15

end
