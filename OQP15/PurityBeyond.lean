module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.ProductExclusion
public import OQP15.ProductStandard

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Maximal
open PurityContact Compress Filter Topology
variable {n m : ℕ}

theorem axis_excluded (hn : 2 ≤ n) (hm : 2 ≤ m)
    {i : Fin n} {j : Fin m} {D : State n m}
    (h : (D,axisProjector i j) ∈ closure (positioned i j))
    (hd : axisProjector i j = 1 - ((n:ℝ)*m-1) • D) : False := by
  let : FirstCountableTopology (State n m) :=
    inferInstanceAs (FirstCountableTopology (Fin n × Fin m → Fin n × Fin m → ℂ))
  obtain ⟨p,hp,hl⟩ := mem_closure_iff_seq_limit.mp (standard_closure h)
  rw [nhds_prod_eq] at hl
  let W (k) := (p k).2
  let R (k) := (p k).1
  let e := center i j
  let z (k) := size (W k *ᵥ e-e)
  let w (k) := size (partialTranspose (W k) *ᵥ e-e)
  have he : axisProjector i j *ᵥ e = e := by
    change vecMulVec e (star e) *ᵥ e = e
    rw [dyad_vec,center_unit,one_smul]
  have hc : Continuous (fun A : State n m => size (A *ᵥ e-e)) :=
    continuous_size.comp ((continuous_vec continuous_id continuous_const).sub continuous_const)
  have hz : Tendsto z atTop (𝓝 0) := by
    have hu := hc.continuousAt.tendsto.comp hl.snd
    rw [he,sub_self,show size (0 : Vec n m) = 0 by simp [size]] at hu
    exact hu
  have ht : Tendsto w atTop (𝓝 0) := by
    have hu := hc.continuousAt.tendsto.comp (cont_pt.continuousAt.tendsto.comp hl.snd)
    have hpt : partialTranspose (axisProjector i j) = axisProjector i j := pt_axis i j
    rw [hpt,he,sub_self,show size (0 : Vec n m) = 0 by simp [size]] at hu
    exact hu
  have hdata (k) : ∃ X T H r, Data i j (W k) (R k) X T H r (z k) (w k) := by
    obtain ⟨hw,hq,hr,ha,hg⟩ := hp k
    exact data_of_bad hn hm hw hq hr ha hg
  choose X T H r hq using hdata
  let u (k : ℕ) := ((X k,T k),(H k,r k))
  have hm' : ∀ k, u k ∈ ({v : Vec n m | star v ⬝ᵥ v = 1} ×ˢ
      {v : Vec n m | star v ⬝ᵥ v = 1}) ×ˢ {p | Sized p.1 p.2} :=
    fun k => ⟨⟨(hq k).hu,(hq k).hv⟩,(hq k).hs⟩
  obtain ⟨⟨⟨B,C⟩,A,s⟩,⟨⟨hB,hC⟩,hs⟩,φ,hφ,hL⟩ :=
    ((compact_units.prod compact_units).prod compact_sized).tendsto_subseq hm'
  rw [nhds_prod_eq,nhds_prod_eq,nhds_prod_eq] at hL
  exact limit_exclusion (W:=W ∘ φ) (R:=R ∘ φ) (H:=H ∘ φ) (X:=X ∘ φ) (T:=T ∘ φ)
    (r:=r ∘ φ) (z:=z ∘ φ) (w:=w ∘ φ) (fun k => hq (φ k)) (fun k => (hp (φ k)).1)
    hL.snd.fst hL.fst.fst hL.fst.snd hL.snd.snd (hz.comp hφ.tendsto_atTop)
    (ht.comp hφ.tendsto_atTop) (hl.fst.comp hφ.tendsto_atTop) hd hn hm hs hB hC

end Maximal

theorem purity_beyond_gurvits_barnum (N M : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M) :
    ∃ η : ℝ, 0 < η ∧ ∀ (ρ : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ),
      IsDensityMatrix ρ → IsAbsolutelyPPT ρ →
      (ρ * ρ).trace.re ≤ 1 / ((N : ℝ) * M - 1) + η →
      IsAbsolutelySeparable ρ :=
  Maximal.beyond_of_axis hN hM ⟨0,by omega⟩ ⟨0,by omega⟩
    (fun _ hp hd => Maximal.axis_excluded hN hM hp hd)
end OpenQuantumProblem15
