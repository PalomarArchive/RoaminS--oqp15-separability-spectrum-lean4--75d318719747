module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.SchmidtBilinear

@[expose] public section

/- OQP15.SchmidtEdge -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Schmidt
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra
variable {n m : ℕ} {R H : State n m} {v : Vec n m}

variable {e : Fin n ↪ Fin m} {s : Fin n → ℝ} {x y : Vec n m} {d : ℝ} {i j k l : Fin n}

theorem Valid.off_nonneg (hp : Valid H e s) (i j) : 0 ≤ off H e i j := by
  by_cases hn : i=j
  · simp [hn,off]
  have he : Pair.prod (Pi.single i (1:ℂ)) (Pi.single (e j) (1:ℂ)) = ket e i j := by
    funext ⟨r,t⟩
    by_cases hr : r=i <;> by_cases ht : t=e j <;> simp [Pair.prod,ket,center,hr,ht]
  have ht := hp (Pi.single i 1) (Pi.single (e j) 1) (by
    rw [phi,he,Kondra.dot_flip,coordinate]
    simp [diagV,hn])
  rw [he,form,coordinate,center_col] at ht
  rw [off,ite_eq_right hn]
  exact ht

theorem pair_power (hne : i ≠ j) (a b c d : ℝ) :
    pairR i j a b * pairR i j c d = pairR i j (a*c) (b*d) := by
  funext k
  by_cases hi : k=i
  · subst k
    simp [pairR,hne]
  by_cases hj : k=j
  · subst k
    simp [pairR,hi]
  simp [pairR,hi,hj]

noncomputable def edgeCost (H : State n m) (e : Fin n ↪ Fin m) (s : Row n) (i j : Fin n) :=
  Q (coeff H e) (pairR i j (s j) (-s i)) (pairR i j (s j) (-s i)) +
    s i*s j*(off H e i j + off H e j i)

theorem Valid.edge (hp : Valid H e s) (hs : ∀ i, 0 ≤ s i) (hne : i ≠ j) :
    0 ≤ edgeCost H e s i j := by
  let a := pairR i j (Real.sqrt (s j)) (Real.sqrt (s i))
  let b := pairR i j (Real.sqrt (s j)) (-Real.sqrt (s i))
  have he : a*b = pairR i j (s j) (-s i) := by
    unfold a b
    rw [pair_power hne,mul_neg,← sq,← sq,Real.sq_sqrt (hs i),Real.sq_sqrt (hs j)]
  have ha : a^2 = pairR i j (s j) (s i) := by
    unfold a
    rw [sq,pair_power hne,← sq,← sq,Real.sq_sqrt (hs i),Real.sq_sqrt (hs j)]
  have hb : b^2 = pairR i j (s j) (s i) := by
    unfold b
    rw [sq,pair_power hne,neg_mul_neg,← sq,← sq,Real.sq_sqrt (hs i),Real.sq_sqrt (hs j)]
  have hz : ∑ k, s k * (a k*b k) = 0 := by
    change ∑ k, s k * (a*b) k = 0
    rw [he]
    simp [pairR,mul_add,mul_ite,Finset.sum_add_distrib,mul_comm]
  have ht := hp.test hz
  rw [he,ha,hb,Q_pair_pair (off H e),show off H e i i = 0 by simp [off],
    show off H e j j = 0 by simp [off]] at ht
  unfold edgeCost
  linarith

end Schmidt

end OpenQuantumProblem15

end

/- OQP15.SchmidtSplit -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Schmidt
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra
variable {n m : ℕ} {R H : State n m} {v : Vec n m}

variable {e : Fin n ↪ Fin m} {s : Fin n → ℝ} {x y : Vec n m} {d : ℝ} {i j k l : Fin n}

noncomputable def restD (H : State n m) (e : Fin n ↪ Fin m) (s : Row n) (i : Fin n) :=
  if s i = 0 then axis H e i i else 0

noncomputable def pay (H R : State n m) (e : Fin n ↪ Fin m) (s : Row n) (i j : Fin n) :=
  weight R e i j * (s j * (axis H e i i / s i) - coeff H e i j + off H e i j)

noncomputable def basic (H R : State n m) (e : Fin n ↪ Fin m) (s : Row n) (i j : Fin n) :=
  lower R e i j * (off H e i j + if i=j then restD H e s i else 0)

theorem Valid.rest (hp : Valid H e s) (i) : 0 ≤ restD H e s i := by
  unfold restD
  split
  · rename_i hi
    have he : Pair.prod (Pi.single i (1:ℂ)) (Pi.single (e i) (1:ℂ)) = ket e i i := by
      funext ⟨r,t⟩
      by_cases hr : r=i <;> by_cases ht : t=e i <;> simp [Pair.prod,ket,center,hr,ht]
    have ht := hp (Pi.single i 1) (Pi.single (e i) 1) (by
      rw [phi,he,Kondra.dot_flip,coordinate]
      simp [diagV,hi])
    rw [he,form,coordinate,center_col] at ht
    exact ht
  exact le_rfl

theorem distribute (h : Boundary R (diagV e s)) (H : State n m) (i) :
    ∑ j, weight R e i j * (s j * (axis H e i i / s i)) =
      lower R e i i * (axis H e i i - restD H e s i) := by
  simp only [← mul_assoc,← Finset.sum_mul,← equilibrium h]
  by_cases hi : s i = 0
  · simp [restD,hi]
  rw [restD,ite_eq_right hi,sub_zero]
  field_simp

theorem row_split (h : Boundary R (diagV e s)) (H : State n m) (i) :
    (∑ j, ((partialTranspose H*R) (i,e j) (i,e j)).re) =
    ∑ j, (basic H R e s i j + pay H R e s i j) := by
  have he (j) : ((partialTranspose H*R) (i,e j) (i,e j)).re =
      (basic H R e s i j + pay H R e s i j) -
      weight R e i j * (s j * (axis H e i i / s i)) +
      (if j=i then lower R e i i * (axis H e i i - restD H e s i) else 0) := by
    rw [cost h,basic,pay]
    by_cases hj : i=j
    · subst j
      rw [weight_self,off,ite_eq_left rfl,ite_eq_left rfl,ite_eq_left rfl]
      ring
    rw [off,ite_eq_right hj,ite_eq_right hj,ite_eq_right (Ne.symm hj)]
    ring
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,distribute h,sub_add_cancel]

end Schmidt

end OpenQuantumProblem15

end
