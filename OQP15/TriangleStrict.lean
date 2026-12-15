module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleNecessary
public import OQP15.TriangleNegPair

@[expose] public section

/- OQP15.TriangleMargins -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr
variable {X Y Z : Vec9} {r t b : ℝ} {D : Big} {w : Idx → ℝ}

variable {x₀ y₀ z₀ : ℝ}

theorem first_necessary (h : Near x₀ y₀ z₀ w) (hD : D ∈ unitaryGroup _ ℂ)
    (hw : IsProductPositive (modelW D w)) (ht : Top (modelW D w))
    (ha : Aligned (modelW D w) t b) :
    let p := p₁ x₀ y₀ z₀
    (p^2-(max t b)^2)*(p-2365/10000) ≤ p*capK (modelW D w) := by
  obtain ⟨hc,he⟩ := model_big h hD hw ht ha
  obtain ⟨X,hn,hd⟩ := neg_first h hD
  obtain ⟨z,u,v,Y,hu,hv,hy,rfl⟩ := decompose X
  exact necessary ha hw ht (model_trace hD h.mass) hc he (h.pair.1.trans_le h.pair.2.1)
    le_rfl (ha.t_pos.trans (le_max_left t b)) hu hv hy z hn hd
    (Or.inl (le_max_left _ _)) (Or.inl (le_max_right _ _))

theorem second_necessary (h : Near x₀ y₀ z₀ w) (hD : D ∈ unitaryGroup _ ℂ)
    (hw : IsProductPositive (modelW D w)) (ht : Top (modelW D w))
    (ha : Aligned (modelW D w) t b) :
    let p := p₂ x₀ y₀ z₀
    (p^2-(min t b)^2)*(p-2365/10000) ≤ p*capK (modelW D w) := by
  obtain ⟨hc,he⟩ := model_big h hD hw ht ha
  rcases le_total t b with h1|h1
  · obtain ⟨X,hn,hd,hz⟩ := neg_pair h hD 2
    obtain ⟨z,u,v,Y,hu,hv,hy,rfl⟩ := decompose X
    rw [min_eq_left h1]
    rw [(mid_entries u v z hy 2 (by decide)).1] at hz
    exact necessary ha hw ht (model_trace hD h.mass) hc he h.pair.1 le_rfl ha.t_pos
      hu hv hy z hn hd (Or.inl le_rfl) (Or.inr hz)
  obtain ⟨X,hn,hd,hz⟩ := neg_pair h hD 1
  obtain ⟨z,u,v,Y,hu,hv,hy,rfl⟩ := decompose X
  rw [min_eq_right h1]
  rw [(mid_entries u v z hy 1 (by decide)).1] at hz
  exact necessary ha hw ht (model_trace hD h.mass) hc he h.pair.1 le_rfl ha.b_pos
    hu hv hy z hn hd (Or.inr hz) (Or.inl le_rfl)

theorem model_leak (h : Near x₀ y₀ z₀ w) (hD : D ∈ unitaryGroup _ ℂ)
    (hw : IsProductPositive (modelW D w)) (ht : Top (modelW D w))
    (ha : Aligned (modelW D w) t b) :
    capK (modelW D w) ≤ leak x₀ y₀ z₀ := by
  have hc := (model_big h hD hw ht ha).1
  have he := (h.deficit hD hw).1
  have hr := model_trace hD h.mass
  have hh : 0 ≤ eps (modelW D w) :=
    (mul_nonneg (peak_nonneg hw) (width_pos hw)).trans (gap_le hw ht hr)
  unfold capK leak
  exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hh he 2) (by norm_num)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hc.le 2) (by norm_num))

end Triangle

end OpenQuantumProblem15

end

/- OQP15.TriangleStrict -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr
variable {X Y Z : Vec9} {r t b : ℝ} {D : Big} {w : Idx → ℝ}

variable {x₀ y₀ z₀ : ℝ}

theorem order_bell (ha : Aligned W t b) (hw : IsProductPositive W)
    (ht : Top W) (hr : W.trace = 1) (hc : 0 < peak W) :
    peak W*bell W ≤ peak W*(1-peak W+width W/2) -
      ((max t b)^2+(min t b)^2+max t b*min t b) := by
  have he := bell_upper ha hw ht hr hc
  rcases le_total t b with h|h
  · rw [max_eq_right h,min_eq_left h]
    linarith only [he]
  rwa [max_eq_left h,min_eq_right h]

theorem strict_margin (h : Near x₀ y₀ z₀ w) (hD : D ∈ unitaryGroup _ ℂ)
    (hw : IsProductPositive (modelW D w)) (ht : Top (modelW D w))
    (ha : Aligned (modelW D w) t b) :
    let R := modelW D w
    0 < min t b - width R/2 - third x₀ y₀ z₀ ∧
    capK R/2 < (-bell R-third x₀ y₀ z₀)*(min t b-width R/2-third x₀ y₀ z₀) := by
  let R := modelW D w
  have hc := (model_big h hD hw ht ha).1
  have hr := model_trace hD h.mass
  have hp : 0 < peak R := lt_trans (by norm_num) hc
  have hk := model_leak h hD hw ht ha
  have hd := (h.deficit hD hw).1
  have h1 := first_necessary h hD hw ht ha
  have h2 := second_necessary h hD hw ht ha
  have hs : width R*(1-width R) ≤ err x₀ y₀ z₀ + 3*leak x₀ y₀ z₀/2 := by
    have hh := (large_leak hw ht hr hc).2
    unfold R
    linarith only [hk,hh,hd]
  have hp₂ : 0 ≤ p₂ x₀ y₀ z₀ := le_trans (by norm_num) h.pair.1.le
  have h3 := flow x₀ y₀ z₀ (width R) (peak R) (max t b) (min t b) (bell R)
    h.hx h.hy h.hz h.total (model_shape h hD hw ht).small.le hp (peak_ceiling h hD)
    (ha.t_pos.trans (le_max_left _ _)) (le_min ha.t_pos ha.b_pos) hs
    (h1.trans (mul_le_mul_of_nonneg_left hk (hp₂.trans h.pair.2.1)))
    (h2.trans (mul_le_mul_of_nonneg_left hk hp₂)) (order_bell ha hw ht hr hp)
  exact ⟨h3.1,lt_of_le_of_lt (by linarith only [hk] :
    capK (modelW D w)/2 ≤ leak x₀ y₀ z₀/2) h3.2⟩

end Triangle

end OpenQuantumProblem15

end
