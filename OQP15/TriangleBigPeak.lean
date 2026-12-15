module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TriangleCoreUpper
public import OQP15.TriangleCoreLower
public import OQP15.TriangleEdge
public import OQP15.TriangleSpectrum

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Triangle
open PurityContact _root_.OpenQuantumProblem15.Maximal Compress OrbitVariation Kondra

variable {W : Big} {A B U : M} {u v x y : V}

open GurvitsBarnum.Contr
variable {X Y Z : Vec9} {r t b : ℝ} {D : Big} {w : Idx → ℝ}

variable {x₀ y₀ z₀ : ℝ}

theorem big_peak (ha : Aligned W t b) (hw : IsProductPositive W) (ht : Top W)
    (hr : W.trace = 1) (hs : Shape W) (hd : eps W ≤ 332/10000)
    (hray : ∃ X : Vec9, X ≠ 0 ∧ 5334/10000 * vn X^2 ≤ qf W X) :
    529/1000 < peak W ∧ xi W < 192/10000 := by
  rcases hs.split with hc|hc
  · have hp : 0 < peak W := lt_trans (by norm_num) hs.lower
    obtain ⟨hh,hk⟩ := small_schur hw ht hr hd hs hc
    obtain ⟨X,hx,hv⟩ := hray
    obtain ⟨z,u,v,Y,hu,hv',hy,rfl⟩ := decompose X
    exact False.elim ((not_lt.mpr hv) (upper_schur hw.1 (edge_orth z u v hy)
      (by linarith : peak W < 5334/10000) hh hk (edge_qf hw ht hu hv' z)
      (core_upper ha hw ht hr hp hy) (edge_cost hw ht hr hp hu hv' hy z) hx))
  exact hc

theorem Near.deficit (h : Near x₀ y₀ z₀ w) (hD : D ∈ unitaryGroup _ ℂ)
    (hw : IsProductPositive (modelW D w)) :
    eps (modelW D w) ≤ err x₀ y₀ z₀ ∧ err x₀ y₀ z₀ < 332/10000 := by
  rw [model_eps hD]
  exact (envelope _ _ _ h.hx h.hy h.hz h.total _ h.mass h.near D hD hw).2

theorem model_big (h : Near x₀ y₀ z₀ w) (hD : D ∈ unitaryGroup _ ℂ)
    (hw : IsProductPositive (modelW D w)) (ht : Top (modelW D w))
    (ha : Aligned (modelW D w) t b) :
    529/1000 < peak (modelW D w) ∧ xi (modelW D w) < 192/10000 :=
  big_peak ha hw ht (model_trace hD h.mass) (model_shape h hD hw ht)
    ((h.deficit hD hw).1.trans (h.deficit hD hw).2.le) (large_vector h hD)

theorem inside_lower (hw : IsProductPositive W) (ht : Top W) (hr : W.trace = 1)
    (hc : 529/1000 < peak W) (he : xi W < 192/10000) (hx : Tail X) (z : ℂ) :
    -(2365/10000) * vn (inside z X)^2 ≤ qf W (inside z X) := by
  by_cases hn : inside z X = 0
  · simp [hn,qf,vn]
  have hg : xi W^2 < (peak W - -(2365/10000))*(-(1-peak W)/2 - -(2365/10000)) := by
    have hh := pow_le_pow_left₀ (xi_pos W) he.le 2
    nlinarith only [hh,hc,sq_nonneg (peak W-529/1000)]
  refine (lower_schur hw.1 (origin_orth (hx.1 0) z) (by linarith : -(2365/10000) < peak W)
    (by linarith : -(2365/10000) < -(1-peak W)/2) hg ?_ (core_lower hw hr hx) ?_ hn).le
  · rw [head_value,origin_size,mul_comm]
  rw [origin_size]
  have hh := pow_le_pow_left₀ (norm_nonneg _) (root_cost hw ht hx z) 2
  rwa [mul_pow,mul_pow] at hh

end Triangle

end OpenQuantumProblem15
