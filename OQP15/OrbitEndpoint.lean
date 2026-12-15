module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.OrbitZero
public import OQP15.OrbitRotate
public import OQP15.OrbitCompact

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OrbitWeight
open RankTwo Filter Topology

theorem affine (E d : ℝ) (x : V) (T : Factor) (v : R3) :
    val (base E x T d) v=E*lengthSq v-d*‖star (last x) ⬝ᵥ v‖^2+val T v := by
  simp only [val,base,add_mulVec,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_add,
    dotProduct_sub,dotProduct_smul,smul_eq_mul,ip_length,P_test,Complex.add_re,
    Complex.sub_re,Complex.re_ofReal_mul,Complex.ofReal_re]

theorem stable {z y : V} {e E d D : ℝ} (h : Contact z y) (ha : Aligned z y)
    (he : e ≤ E) (hd : D < d+(E-e)) (v : R3) (T : Factor) :
    val (base e z T d) v ≤ val (base E z T D) v := by
  rw [affine,affine]
  have hw : lengthSq (last z) ≤ 1 := by
    have hh := nonzero_mass h ha
    simpa [lengthSq,last,tailMass,ha.2.1] using hh.le
  have hh := (dot_est (last z) v).trans (mul_le_of_le_one_left (length_pos _) hw)
  linarith only [mul_le_mul_of_nonneg_right hd.le (sq_nonneg ‖star (last z) ⬝ᵥ v‖),
    mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr he)]

def Test (x y : V) (E D : ℝ) :=
  Success (base E x (total y) D) (zeroRow x) (zeroRow y) (oneRow x) (oneRow y)

theorem endpoint {x y : V} (h : Contact x y) (ha : Aligned x y) :
    ∃ U : Basis2, ∀ e : ℝ, e < C₀ → ¬ Test x y e (price x (C₀,U)) := by
  let _ : CompactSpace Basis2 := basis_compact
  by_contra! hbad
  let S : Set (ℝ × Basis2) := {p | Test x y ((p.1+C₀)/2) (price x p)}
  have hs (U : Basis2) : (C₀,U) ∈ interior S := by
    obtain ⟨e,he,h₀⟩ := hbad U
    rw [mem_interior_iff_mem_nhds]
    have ht : ContinuousAt (fun p : ℝ × Basis2 => (p.1+C₀)/2) (C₀,U) := by fun_prop
    have h₁ := ht.eventually (Ioi_mem_nhds (show e < (C₀+C₀)/2 by linarith))
    have h₂ := ((price_at h ha U).sub ht).eventually
      (Iio_mem_nhds (show price x (C₀,U)-(C₀+C₀)/2 < price x (C₀,U)-e by linarith))
    filter_upwards [h₁,h₂] with p hp hq
    change e < (p.1+C₀)/2 at hp
    change price x p-(p.1+C₀)/2 < price x (C₀,U)-e at hq
    change Test x y ((p.1+C₀)/2) (price x p)
    intro a b
    have hv (v : R3) := stable h ha hp.le
      (show price x p < price x (C₀,U)+((p.1+C₀)/2-e) by linarith) v (total y)
    exact (h₀ a b).trans (add_le_add (hv a) (hv b))
  obtain ⟨V,hV,hc,hv⟩ := uniform_fibre S C₀ hs
  have hr : Continuous (reserve x) := by unfold reserve; fun_prop
  have hh : ∀ᶠ c in 𝓝[<] C₀, c ∈ V ∧ 0 < c ∧ 0 < reserve x c ∧ c<C₀ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hc),
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds pos),
      mem_nhdsWithin_of_mem_nhds (hr.continuousAt.eventually (Ioi_mem_nhds (reserve_pos x))),
      self_mem_nhdsWithin] with c h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂,h₃,h₄⟩
  obtain ⟨c,hc,hp,hR,hl⟩ := hh.exists
  obtain ⟨U,hu⟩ := failed hp h ha hR (nonzero_mass h ha)
    (show c < (c+C₀)/2 by linarith) (show (c+C₀)/2 < C₀ by linarith)
  exact hu (rotate_success U (x:=x) (y:=y) (hv c hc U))

end OrbitWeight
end OpenQuantumProblem15
