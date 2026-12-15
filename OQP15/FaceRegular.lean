module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.TangentReduction

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace PurityContact

open Filter Topology
variable {n m : ℕ}

noncomputable def phi (v : Vec n m) (x y) := star v ⬝ᵥ Pair.prod x y

def EntangledVector (v : Vec n m) : Prop :=
  ∃ a c b d, phi v a b * phi v c d ≠ phi v a d * phi v c b

theorem phi_mix (v : Vec n m) (x a y) (t s : ℂ) :
    phi v (t • x + s • a) y = t * phi v x y + s * phi v a y := by
  simp only [phi,dotProduct,Pair.prod,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem transverse {v : Vec n m} (hv : EntangledVector v) (y) :
    ∃ a b, phi v a y = 0 ∧ phi v a b ≠ 0 := by
  obtain ⟨a,c,b,d,h⟩ := hv
  by_cases ha : phi v a y = 0
  · by_cases hb : phi v a b = 0
    · exact ⟨a,d,ha,fun hd => h (by rw [hb,hd,zero_mul,zero_mul])⟩
    exact ⟨a,b,ha,hb⟩
  let x := phi v a y • c + (-phi v c y) • a
  have hx : phi v x y = 0 := by unfold x; rw [phi_mix]; ring
  by_cases hb : phi v x b = 0
  · refine ⟨x,d,hx,fun hd => ?_⟩
    unfold x at hb hd
    rw [phi_mix] at hb hd
    apply h
    apply mul_left_cancel₀ ha
    linear_combination phi v a b * hd - phi v a d * hb
  exact ⟨x,b,hx,hb⟩

theorem regular_product {v : Vec n m} {H : State n m} (hs : FaceSupport v H)
    (x b y) (hx : phi v x b ≠ 0) (hy : phi v x y = 0) :
    0 ≤ (form H (Pair.prod x y)).re := by
  have hp := hs.2.2.2.2 x b y
  have he : Pair.prod x (skew v x b y) = phi v x b • Pair.prod x y := by
    change Pair.prod x (phi v x b • y - phi v x y • b) = _
    rw [hy,zero_smul,sub_zero]
    ext
    simp only [Pair.prod,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he,form,star_smul,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,← mul_assoc,Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,
    Complex.re_ofReal_mul] at hp
  exact nonneg_of_mul_nonneg_right hp (sq_pos_of_pos (norm_pos_iff.mpr hx))

theorem all_products {v : Vec n m} {H : State n m} (hs : FaceSupport v H)
    (hv : EntangledVector v) (x y) (hy : phi v x y = 0) :
    0 ≤ (form H (Pair.prod x y)).re := by
  obtain ⟨a,b,ha,hb⟩ := transverse hv y
  by_cases hx : phi v x b ≠ 0
  · exact regular_product hs x b y hx hy
  push Not at hx
  let f (t : ℝ) := Pair.prod (x + (t:ℂ) • a) y
  have hc : Continuous f := by
    apply continuous_pi
    intro i
    simp only [f,Pair.prod,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop
  have hf := Complex.continuous_re.comp (continuous_dot hc
    (continuous_vec (continuous_const (y:=H)) hc))
  have hz : 0 ≤ (form H (f 0)).re := by
    apply ge_of_tendsto (hf.continuousAt.tendsto.comp
      tendsto_one_div_add_atTop_nhds_zero_nat)
    refine Eventually.of_forall fun i => ?_
    let t : ℝ := 1 / ((i:ℝ)+1)
    have ht : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold t; positivity)
    apply regular_product hs (x + (t:ℂ) • a) b y
    · simpa only [one_smul] using
        (show phi v ((1:ℂ) • x + (t:ℂ) • a) b ≠ 0 by
          rw [phi_mix,hx,mul_zero,zero_add]
          exact mul_ne_zero ht hb)
    · simpa only [one_smul] using (show phi v ((1:ℂ) • x + (t:ℂ) • a) y = 0 by
        rw [phi_mix,hy,ha,mul_zero,mul_zero,zero_add])
  simpa [f] using hz

end PurityContact
end OpenQuantumProblem15
