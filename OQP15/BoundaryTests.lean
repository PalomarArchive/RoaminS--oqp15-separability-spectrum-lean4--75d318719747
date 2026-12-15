module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.KondraBeyond

@[expose] public section

/- OQP15.BoundarySupport -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace PurityContact
open _root_.OpenQuantumProblem15.Maximal Compress Kondra
variable {n m : ℕ} {R W : State n m} {v : Vec n m}

def Obstruction (R : State n m) (v : Vec n m) (H : State n m) : Prop :=
  H.IsHermitian ∧ H *ᵥ v = 0 ∧ 0 < H.trace.re ∧ (H * partialTranspose R).trace.re ≤ 0 ∧
  ∀ x b y, 0 ≤ (form H (Pair.prod x (skew v x b y))).re

theorem unit_contact (hw : IsProductPositive W) (ht : W.trace.re = 1)
    (hu : star v ⬝ᵥ v = 1) (hp : (form W v).re ≥ 1) : W = proj v := by
  let G := W-proj v
  have hh : G.IsHermitian := hw.1.sub (proj_hermitian v)
  have he : proj v * proj v = proj v := by
    rw [proj,mul_vecMulVec,dyad_vec,hu,one_smul]
  have hv : (W*proj v).trace = form W v := by
    rw [proj,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
    rfl
  have hg : (G*G).trace.re ≤ 0 := by
    have hc := bp_frobenius_sq_le_trace_sq W hw
    rw [ht,one_pow] at hc
    unfold G
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,he,trace_sub,trace_sub,trace_sub,
      trace_mul_comm (proj v),hv,proj,trace_vecMulVec,dotProduct_comm,hu,
      Complex.sub_re,Complex.sub_re,Complex.sub_re,Complex.one_re]
    linarith
  rw [Bridge.re_trace_mul_self hh] at hg
  suffices G = 0 from sub_eq_zero.mp this
  ext i j : 2
  have hi := Finset.single_le_sum (s:=Finset.univ)
    (f:=fun a => ∑ b, ‖G a b‖^2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hj := Finset.single_le_sum (s:=Finset.univ)
    (f:=fun b => ‖G i b‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  exact norm_eq_zero.mp (by nlinarith only [hj.trans (hi.trans hg)])

theorem compress_obstruction (hw : IsProductPositive W) (ht : W.trace.re = 1)
    (hu : star v ⬝ᵥ v = 1) (hz : partialTranspose R *ᵥ v = 0)
    (hr : IsPPT R) (hg : (W * partialTranspose R).trace.re ≤ 0)
    (he : W ≠ proj v) : ∃ H, Obstruction R v H := by
  let P := proj v
  let Q := 1-P
  have hp : P.IsHermitian := proj_hermitian v
  have hh : Q.IsHermitian := isHermitian_one.sub hp
  have hq : Q*Q=Q := by
    have hpp : P*P=P := by unfold P; rw [proj,mul_vecMulVec,dyad_vec,hu,one_smul]
    unfold Q
    rw [Matrix.sub_mul,one_mul,Matrix.mul_sub,mul_one,hpp,sub_self,sub_zero]
  have hv : Q *ᵥ v = 0 := by
    unfold Q P
    rw [sub_mulVec,one_mulVec,proj,dyad_vec,hu,one_smul,sub_self]
  have hl : partialTranspose R * Q = partialTranspose R := by
    unfold Q P
    rw [Matrix.mul_sub,mul_one,proj,mul_vecMulVec,hz]
    simp
  have hk := congrArg conjTranspose hl
  rw [conjTranspose_mul,hh.eq,hr.isHermitian.eq] at hk
  refine ⟨Q*W*Q,sandwich_herm hh hw.1,?_,?_,?_,?_⟩
  · rw [← mulVec_mulVec,hv,mulVec_zero]
  · have hf : (form W v).re < 1 := lt_of_not_ge (fun h => he (unit_contact hw ht hu h))
    rw [trace_mul_cycle,hq,trace_mul_comm]
    unfold Q P
    rw [Matrix.mul_sub,mul_one,trace_sub,proj,mul_vecMulVec,trace_vecMulVec,
      dotProduct_comm,Complex.sub_re,ht]
    exact sub_pos.mpr hf
  · rw [Matrix.mul_assoc,hk,Matrix.mul_assoc,trace_mul_comm Q,Matrix.mul_assoc,hl]
    exact hg
  · intro x b y
    let u := Pair.prod x (skew v x b y)
    have hfix : Q *ᵥ u = u := by
      unfold Q P u
      rw [sub_mulVec,one_mulVec,proj,dyad_vec,skew_zero,zero_smul,sub_zero]
    change 0 ≤ (pairing _ u u).re
    rw [sandwich hh,hfix]
    exact hw.2 _ _

theorem Boundary.obstruction (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hp : Boundary R v) : ∃ H, Obstruction R v H := by
  obtain ⟨hc,_,ha,_,hu,hv,hz,_⟩ := hp
  obtain ⟨W,hw,ht,hg,_,hd⟩ := ppt_witness hn hm hc
  by_cases he : partialTranspose W = proj v
  · rw [he] at hd
    have hh : proj v *ᵥ v = v := by rw [proj,dyad_vec,hu,one_smul]
    obtain ⟨H,hs,hk,hl,⟨i,j,hij⟩,hf⟩ := tangent_limit hd (v:=v) (by
      rw [form,hh,hu,Complex.one_re]
      exact one_pos)
    have hne : H ≠ 0 := by
      intro h
      change ‖H i j‖ = 1 at hij
      simp [h] at hij
    have hn' (x b y) : 0 ≤ (form H (Pair.prod x (skew v x b y))).re := by
      simpa only [hh] using hf x b y
    exact ⟨H,hs,hk,lt_of_not_ge (fun h =>
      face_impossible (H:=H) ⟨hs,hk,h,hne,hn'⟩ hv hu),hl,hn'⟩
  have hr : IsPPT R := by simpa using ha 1 (Submonoid.one_mem _)
  exact compress_obstruction (flip_bp hw) ht hu hz hr (by rwa [pt_trace_pair]) he

end PurityContact

end OpenQuantumProblem15

end

/- OQP15.BoundaryTests -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace PurityContact
open _root_.OpenQuantumProblem15.Maximal Compress Filter Topology
variable {n m : ℕ} {R H : State n m} {v : Vec n m}

theorem skew_regular {v : Vec n m} {H : State n m} (hs : ∀ x b y, 0 ≤ (form H (Pair.prod x (skew v x b y))).re)
    (x b y) (hx : phi v x b ≠ 0) (hy : phi v x y = 0) :
    0 ≤ (form H (Pair.prod x y)).re := by
  have hp := hs x b y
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

theorem skew_tests {v : Vec n m} {H : State n m} (hs : ∀ x b y, 0 ≤ (form H (Pair.prod x (skew v x b y))).re)
    (hv : EntangledVector v) (x y) (hy : phi v x y = 0) :
    0 ≤ (form H (Pair.prod x y)).re := by
  obtain ⟨a,b,ha,hb⟩ := transverse hv y
  by_cases hx : phi v x b ≠ 0
  · exact skew_regular hs x b y hx hy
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
    apply skew_regular hs (x + (t:ℂ) • a) b y
    · simpa only [one_smul] using
        (show phi v ((1:ℂ) • x + (t:ℂ) • a) b ≠ 0 by
          rw [phi_mix,hx,mul_zero,zero_add]
          exact mul_ne_zero ht hb)
    · simpa only [one_smul] using (show phi v ((1:ℂ) • x + (t:ℂ) • a) y = 0 by
        rw [phi_mix,hy,ha,mul_zero,mul_zero,zero_add])
  simpa [f] using hz


theorem Boundary.exceeds (h : Boundary R v) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    ¬ Kondra.Test R (((n:ℝ)+1)/(n-1)) := by
  intro hx
  obtain ⟨hp,hr,ha,hd,_⟩ := h
  obtain ⟨c,hc,h⟩ := Kondra.centered hn hr hx
  have hh : (((n:ℝ):ℂ) • (1 : State n m) - (c:ℂ) • R).IsHermitian := by
    rw [IsHermitian,conjTranspose_sub,conjTranspose_smul,conjTranspose_smul,
      conjTranspose_one,hr.1.isHermitian.eq]
    simp
  have ht : IsPPT R := by simpa using ha 1 (Submonoid.one_mem _)
  exact Kondra.Model.exclude (R:=R) (c:=c) (A:=((n:ℝ):ℂ) • (1 : State n m) - (c:ℂ) • R)
    ⟨hn,hm,hc,hr,hd,ht,h,hh,rfl⟩ hp

theorem Boundary.restricted (h : Boundary R v) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    ∃ H, H.IsHermitian ∧ H *ᵥ v = 0 ∧ 0 < H.trace.re ∧ (H * partialTranspose R).trace.re ≤ 0 ∧
      ∀ x y, phi v x y = 0 → 0 ≤ (form H (Pair.prod x y)).re := by
  obtain ⟨H,hh,hk,ht,hg,hs⟩ := h.obstruction hn hm
  exact ⟨H,hh,hk,ht,hg,skew_tests hs h.2.2.2.2.2.1⟩


end PurityContact
end OpenQuantumProblem15

end
