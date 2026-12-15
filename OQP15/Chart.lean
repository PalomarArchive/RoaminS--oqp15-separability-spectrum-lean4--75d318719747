module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.MixedMoment
public import OQP15.FiberTrace

@[expose] public section

/- OQP15.Restricted -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Compress
open PurityContact

variable {n m : ℕ}

def Restricted (H P : State n m) :=
  H.IsHermitian ∧ (∃ v : Vec n m, P = vecMulVec v (star v)) ∧
  ∀ x y, L P x y x y = 0 → 0 ≤ (L H x y x y).re

theorem dyad_phi (v : Vec n m) (x y) :
    L (vecMulVec v (star v)) x y x y = 0 ↔ phi v x y = 0 := by
  rw [dyad_L,norm2]
  have e : star (star (Pair.prod x y) ⬝ᵥ v) = phi v x y := by
    simp only [phi,dotProduct,star_sum,star_mul,Pi.star_apply,star_star]
  rw [mul_eq_zero,e,← e,star_eq_zero,or_self]

theorem restricted_of_face {v : Vec n m} {H : State n m} (hs : FaceSupport v H)
    (hv : EntangledVector v) : Restricted H (vecMulVec v (star v)) :=
  ⟨hs.1,⟨v,rfl⟩,fun x y h => all_products hs hv x y ((dyad_phi v x y).mp h)⟩

theorem restricted_good {H P : State n m} (h : Restricted H P) : Good H P := by
  obtain ⟨hh,⟨v,rfl⟩,ht⟩ := h
  intro x
  rw [contract_eval]
  apply (fiber_trace (herm_eval hh x) _ ?_).1
  intro y hy
  rw [← same]
  exact ht _ _ ((dyad_phi v x y).mpr ((contract_dot v x y).symm.trans hy))

theorem restricted_rev {H P : State n m} (h : Restricted H P) :
    Restricted (rev H) (rev P) := by
  obtain ⟨hh,⟨v,rfl⟩,ht⟩ := h
  refine ⟨?_,⟨fun i => v i.swap,rfl⟩,fun x y hxy => ?_⟩
  · ext i j : 2
    exact hh.apply i.swap j.swap
  rw [rev_L] at hxy ⊢
  exact ht _ _ hxy

theorem local_L (H : State n m) (U : Matrix (Fin n) (Fin n) ℂ) (x y) :
    let V := U ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
    L (Vᴴ * H * V) x y x y = L H (U *ᵥ x) y (U *ᵥ x) y := by
  let V := U ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
  have he : V *ᵥ Pair.prod x y = Pair.prod (U *ᵥ x) y := by
    funext ⟨i,j⟩
    simp [V,Pair.prod,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,
      mul_ite,ite_mul,Finset.sum_mul,mul_assoc]
  change L (Vᴴ * H * V) x y x y = _
  rw [L,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← star_mulVec,he]
  rfl

theorem restricted_local {H P : State n m} (h : Restricted H P)
    (U : Matrix (Fin n) (Fin n) ℂ) :
    let V := U ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
    Restricted (Vᴴ * H * V) (Vᴴ * P * V) := by
  obtain ⟨hh,⟨v,rfl⟩,ht⟩ := h
  let V := U ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
  refine ⟨?_,⟨Vᴴ *ᵥ v,?_⟩,fun x y hxy => ?_⟩
  · rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      hh.eq,Matrix.mul_assoc]
  · change Vᴴ * vecMulVec v (star v) * V = _
    rw [mul_vecMulVec,vecMulVec_mul,star_mulVec,conjTranspose_conjTranspose]
  rw [local_L] at hxy ⊢
  exact ht _ _ hxy

end Compress
end OpenQuantumProblem15

end

/- OQP15.MixedRotate -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Compress
open PurityContact

variable {n m : ℕ}

theorem mixed_rotated {H P : State n m} (h : Restricted H P)
    (i : Fin n) (x : Fin n → ℂ) (hx : star x ⬝ᵥ x = 1) :
    (defect (eval H x) (eval P x)).re ≤ 2*(H.trace*P.trace - (H*P).trace).re := by
  obtain ⟨U,hu,hc⟩ := column i x hx
  let V := U ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
  have hv : Vᴴ ∈ unitaryGroup _ ℂ := by
    rw [mem_unitaryGroup_iff]
    change Vᴴ * (Vᴴ)ᴴ = 1
    have hh : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hu
    rw [conjTranspose_conjTranspose]
    unfold V
    rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,hh,
      Matrix.one_mul,one_kronecker_one]
  have hs (T : State n m) : piece (Vᴴ * T * V) i i = eval T x := by
    ext a b : 2
    simp [piece,V,eval,Matrix.mul_apply,conjTranspose_apply,Fintype.sum_prod_type,
      Matrix.one_apply,hc,mul_ite,ite_mul,apply_ite (star : ℂ → ℂ),Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have he : V * Vᴴ = 1 := by
    have hu' : star Vᴴ * Vᴴ = 1 := mem_unitaryGroup_iff'.mp hv
    change (Vᴴ)ᴴ * Vᴴ = 1 at hu'
    rwa [conjTranspose_conjTranspose] at hu'
  have ht (T : State n m) : (Vᴴ * T * V).trace = T.trace := by
    rw [trace_mul_cycle,he,one_mul]
  have hl : Restricted (Vᴴ * H * V) (Vᴴ * P * V) := restricted_local h U
  have hh := mixed_axis (restricted_good hl) (restricted_good (restricted_rev hl)) i
  have ep : (Vᴴ * H * V * (Vᴴ * P * V)).trace = (H*P).trace := by
    have ee : Vᴴ * H * V * (Vᴴ * P * V) = Vᴴ * (H*P) * V := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V Vᴴ,he,Matrix.one_mul]
    rw [ee,ht]
  rw [hs,hs,ht,ht,ep] at hh
  exact hh

theorem fiber_vanish {v : Vec n m} {H : State n m} (hs : FaceSupport v H)
    (hv : EntangledVector v) (x : Fin n → ℂ) (hx : star x ⬝ᵥ x = 1)
    (hw : contract v x ≠ 0) (y) (hy : phi v x y = 0)
    (hu : star v ⬝ᵥ v = 1) : form H (Pair.prod x y) = 0 := by
  obtain ⟨i⟩ : Nonempty (Fin n) := by
    by_contra! h
    simp [dotProduct] at hx
  have hr := restricted_of_face hs hv
  have hl := mixed_rotated hr i x hx
  rw [contract_eval,trace_vecMulVec,dotProduct_comm,hu,mul_one,
    mul_vecMulVec,hs.2.1] at hl
  have he : (defect (eval H x) (vecMulVec (contract v x) (star (contract v x)))).re ≤ 0 := by
    simp at hl
    linarith only [hl,hs.2.2.1]
  change L H x y x y = 0
  rw [same]
  apply (fiber_trace (herm_eval hs.1 x) _ ?_).2 he hw y ((contract_dot v x y).trans hy)
  intro z hz
  rw [← same]
  exact all_products hs hv _ _ ((contract_dot v x z).symm.trans hz)

end Compress
end OpenQuantumProblem15

end

/- OQP15.Chart -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Compress
open PurityContact

variable {n m : ℕ}

noncomputable def chart (v : Vec n m) (x b y) := Pair.prod x (skew v x b y)

theorem chart_mix (v : Vec n m) (x a b y) (t : ℂ) :
    chart v (x+t • a) b y = chart v x b y +
    t • (Pair.prod x (skew v a b y) + Pair.prod a (skew v x b y)) + t^2 • chart v a b y := by
  have he (z) : phi v (x+t • a) z = phi v x z + t*phi v a z := by
    simpa only [one_smul,one_mul] using phi_mix v x a z 1 t
  have hs : skew v (x+t • a) b y = skew v x b y + t • skew v a b y := by
    change phi v (x+t • a) b • y - phi v (x+t • a) y • b =
      (phi v x b • y - phi v x y • b) + t • (phi v a b • y - phi v a y • b)
    rw [he,he,add_smul,add_smul,smul_sub,smul_smul,smul_smul]
    abel
  unfold chart
  rw [hs]
  ext i
  simp only [Pair.prod,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem chart_scale (v : Vec n m) (x b y) (t : ℂ) :
    chart v (t • x) b y = t^2 • chart v x b y := by
  have hz (u : Fin m → ℂ) : Pair.prod (0 : Fin n → ℂ) u = 0 := by
    ext i
    simp [Pair.prod]
  have hw (u : Fin n → ℂ) : Pair.prod u (0 : Fin m → ℂ) = 0 := by
    ext i
    simp [Pair.prod]
  simpa only [chart,skew,hz,hw,dotProduct_zero,zero_smul,sub_zero,add_zero,zero_add,
    smul_zero] using chart_mix v 0 x b y t

open GurvitsBarnum.Contr in
theorem chart_zero {v : Vec n m} {H : State n m} (hs : FaceSupport v H)
    (hv : EntangledVector v) (hu : star v ⬝ᵥ v = 1) (x b y) :
    form H (chart v x b y) = 0 := by
  have hh (a) (ha : star a ⬝ᵥ a = 1) : form H (chart v a b y) = 0 := by
    by_cases hw : contract v a = 0
    · have h (z) : star v ⬝ᵥ Pair.prod a z = 0 := by
        change phi v a z = 0
        rw [← contract_dot,hw,star_zero,zero_dotProduct]
      have hy : skew v a b y = 0 := by rw [skew,h,h,zero_smul,zero_smul,sub_zero]
      rw [chart,hy]
      simp [form,Pair.prod,dotProduct,mulVec]
    exact fiber_vanish hs hv a ha hw _ (skew_zero v a b y) hu
  by_cases hx : x = 0
  · simp [hx,chart,form,Pair.prod,dotProduct,mulVec]
  have hn : vn x ≠ 0 := by unfold vn; simpa using hx
  let c : ℂ := (vn x : ℂ)⁻¹
  have hc : c^2 ≠ 0 := pow_ne_zero _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr hn))
  have he : star (c • x) ⬝ᵥ (c • x) = 1 := by
    rw [star_dot_self_eq,vn_smul]
    simp [c,Real.norm_of_nonneg (vn_nonneg x),hn]
  have hz := hh _ he
  rw [chart_scale,form,star_smul,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul] at hz
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (star_ne_zero.mpr hc))).resolve_left hc

end Compress
end OpenQuantumProblem15

end
