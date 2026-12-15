module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.ChartPolar
public import OQP15.ChartSpan

@[expose] public section

/- OQP15.EntangledFace -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Compress
open PurityContact

variable {n m : ℕ}

theorem face_impossible {v : Vec n m} {H : State n m} (hs : FaceSupport v H)
    (hv : EntangledVector v) (hu : star v ⬝ᵥ v = 1) : False := by
  have ha (u w) : star (H *ᵥ u) ⬝ᵥ w = pairing H u w := by
    rw [star_mulVec,hs.1.eq,← dotProduct_mulVec]
    rfl
  have hz (u) : star (H *ᵥ u) ⬝ᵥ v = 0 := by
    rw [ha,pairing,hs.2.1,dotProduct_zero]
  have hc (x b y) : H *ᵥ chart v x b y = 0 := by
    apply chart_span hv hu (hz _)
    intro a c z
    rw [ha]
    exact orthogonal_chart hs hv hu x b y a c z
  have hh (u) : H *ᵥ u = 0 := by
    apply chart_span hv hu (hz _)
    intro a c z
    rw [ha,pairing,hc,dotProduct_zero]
  apply hs.2.2.2.1
  ext i j : 2
  simpa [Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite] using
    congrFun (hh (Pi.single j (1:ℂ))) i

theorem product_of_minors {v : Vec n m} (hu : star v ⬝ᵥ v = 1) (hv : ¬ EntangledVector v) :
    ∃ a b, v = Pair.prod a b := by
  have hn : v ≠ 0 := by intro h; simp [h] at hu
  obtain ⟨⟨i,j⟩,hij⟩ := Function.ne_iff.mp hn
  change v (i,j) ≠ 0 at hij
  unfold EntangledVector at hv
  push Not at hv
  refine ⟨fun k => v (k,j),fun l => v (i,l)/v (i,j),?_⟩
  funext ⟨k,l⟩
  have he := hv (axis k) (axis i) (axis l) (axis j)
  simp only [phi_axis] at he
  have ht := congrArg star he
  simp only [star_mul,star_star] at ht
  change v (k,l) = v (k,j)*(v (i,l)/v (i,j))
  field_simp
  linear_combination ht

theorem beyond_of_product (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hp : ∀ R W : State n m, (R,W) ∈ closure (bad n m) →
      W = 1 - ((n:ℝ)*m-1) • R →
      ∀ a b, star (Pair.prod a b) ⬝ᵥ Pair.prod a b = 1 →
      W = vecMulVec (Pair.prod a b) (star (Pair.prod a b)) → False) :
    ∃ η : ℝ, 0 < η ∧ ∀ R : State n m, IsDensityMatrix R → IsAbsolutelyPPT R →
      (R*R).trace.re ≤ 1 / ((n:ℝ)*m-1)+η → IsAbsolutelySeparable R := by
  apply tangent_reduction hn hm
  intro R W hbad he v hu hW H hs
  by_cases hv : EntangledVector v
  · exact face_impossible hs hv hu
  obtain ⟨a,b,rfl⟩ := product_of_minors hu hv
  rcases hW with hW|hW
  · exact hp R W hbad he a b hu hW
  have hh : W = vecMulVec (Pair.prod a (star b)) (star (Pair.prod a (star b))) := by
    have hg : W = partialTranspose (partialTranspose W) := rfl
    rw [hg,hW]
    ext ⟨i,j⟩ ⟨k,l⟩ : 2
    simp only [partialTranspose,vecMulVec_apply,Pair.prod,Pi.star_apply,star_mul,star_star]
    ring
  have ht := full_trace (limits hbad).2.2.1.1 (limits hbad).2.2.2.1
  change W.trace = 1 at ht
  exact hp R W hbad he a (star b) (by rwa [dotProduct_comm,← trace_vecMulVec,← hh]) hh

end Compress
end OpenQuantumProblem15

end

/- OQP15.ProductMaximum -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Maximal
open PurityContact Compress
variable {n m : ℕ}

def Peaked (W : State n m) (i : Fin n) (j : Fin m) :=
  ∀ (x : Fin n → ℂ) (y : Fin m → ℂ), star x ⬝ᵥ x = 1 → star y ⬝ᵥ y = 1 →
    (L W x y x y).re ≤ (W (i,j) (i,j)).re

theorem axis_unit (i : Fin n) : star (axis i) ⬝ᵥ axis i = 1 := by
  simp [axis,Pi.single_apply,dotProduct,apply_ite (star : ℂ → ℂ)]

theorem compact_factor : IsCompact {x : Fin n → ℂ | star x ⬝ᵥ x = 1} := by
  have hc : Continuous (fun x : Fin n → ℂ => star x ⬝ᵥ x) := by
    unfold dotProduct
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).star.mul (continuous_apply i)
  apply (isCompact_univ_pi (fun _ : Fin n => isCompact_closedBall (0:ℂ) 1)).of_isClosed_subset
    (isClosed_eq hc continuous_const)
  intro x hx i _
  rw [Metric.mem_closedBall,dist_zero_right]
  change star x ⬝ᵥ x = 1 at hx
  have ht := Bridge.trace_vecMulVec_self_star x
  rw [trace_vecMulVec,dotProduct_comm,hx] at ht
  have h : ∑ j, ‖x j‖^2 = 1 := by exact_mod_cast ht.symm
  have hi := Finset.single_le_sum (s := Finset.univ) (f := fun j => ‖x j‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith

theorem maximum (W : State n m) (i : Fin n) (j : Fin m) :
    ∃ a b, star a ⬝ᵥ a = 1 ∧ star b ⬝ᵥ b = 1 ∧
    ∀ x y, star x ⬝ᵥ x = 1 → star y ⬝ᵥ y = 1 →
      (L W x y x y).re ≤ (L W a b a b).re := by
  have hp : Continuous (fun p : (Fin n → ℂ) × (Fin m → ℂ) => Pair.prod p.1 p.2) :=
    continuous_pi fun k => ((continuous_apply k.1).comp continuous_fst).mul
      ((continuous_apply k.2).comp continuous_snd)
  have hc := Complex.continuous_re.comp
    (continuous_dot hp (continuous_vec (continuous_const (y:=W)) hp))
  obtain ⟨⟨a,b⟩,⟨ha,hb⟩,he⟩ := (compact_factor.prod compact_factor).exists_isMaxOn
    ⟨(axis i,axis j),axis_unit i,axis_unit j⟩ hc.continuousOn
  exact ⟨a,b,ha,hb,fun x y hx hy => he (show (x,y) ∈ _ from ⟨hx,hy⟩)⟩

theorem closed_peak (i : Fin n) (j : Fin m) : IsClosed {W : State n m | Peaked W i j} := by
  unfold Peaked
  refine closed_all fun x => closed_all fun y => closed_all fun _ => closed_all fun _ => ?_
  exact isClosed_le (Complex.continuous_re.comp (cont_form (Pair.prod x y)))
    (Complex.continuous_re.comp (continuous_id.matrix_elem (i,j) (i,j)))

theorem moved (U : Matrix (Fin n) (Fin n) ℂ) (V : Matrix (Fin m) (Fin m) ℂ)
    (x y) : (U ⊗ₖ V) *ᵥ Pair.prod x y = Pair.prod (U *ᵥ x) (V *ᵥ y) := by
  funext ⟨i,j⟩
  simp only [Pair.prod,mulVec,dotProduct,kroneckerMap_apply,Fintype.sum_prod_type,
    Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem moved_L (U : Matrix (Fin n) (Fin n) ℂ) (V : Matrix (Fin m) (Fin m) ℂ)
    (W : State n m) (x y) :
    L ((U ⊗ₖ V)ᴴ * W * (U ⊗ₖ V)) x y x y =
      L W (U *ᵥ x) (V *ᵥ y) (U *ᵥ x) (V *ᵥ y) := by
  rw [L,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← star_mulVec,moved]
  rfl

end Maximal
end OpenQuantumProblem15

end
