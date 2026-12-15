module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.ProductData

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Maximal
open PurityContact Compress Filter Topology
variable {n m : ℕ}

theorem continuous_dy {A : Type*} [TopologicalSpace A] {x y : A → Vec n m}
    (hx : Continuous x) (hy : Continuous y) : Continuous (fun p => dy (x p) (y p)) :=
  continuous_matrix fun i j => ((continuous_apply i).comp hx).mul
    ((continuous_apply j).comp hy).star

theorem continuous_corr (e : Vec n m) : Continuous (fun p : (Vec n m × Vec n m) × ℝ =>
    correction e p.1.1 p.1.2 p.2 (distFactor p.2)) := by
  let A := (Vec n m × Vec n m) × ℝ
  have hx : Continuous (fun p : A => p.1.1) := continuous_fst.comp continuous_fst
  have ht : Continuous (fun p : A => p.1.2) := continuous_snd.comp continuous_fst
  have hz : Continuous (fun p : A => p.2) := continuous_snd
  have hd : Continuous (fun p : A => distFactor p.2) :=
    (continuous_const.add (hz.pow 2)).sqrt
  have hi := hd.inv₀ (fun p => (dist_pos p.2).ne')
  have hp : Continuous (fun p : A => plane e p.1.1) :=
    continuous_const.add (continuous_dy hx hx)
  have hk : Continuous (fun p : A => turn e p.1.1) :=
    (continuous_dy hx continuous_const).sub (continuous_dy continuous_const hx)
  have hq : Continuous (fun p : A => partialTranspose (proj p.1.2)) :=
    cont_pt.comp (continuous_dy ht ht)
  have hg : Continuous (fun p : A => generator e p.1.1 p.2 (distFactor p.2)) := by
    have hu := hz.div (hd.mul (hd.add (continuous_const (y:=(1:ℝ)))))
      (fun p => mul_ne_zero (dist_pos _).ne' (add_pos (dist_pos p.2) one_pos).ne')
    exact ((Complex.continuous_ofReal.comp hu.neg).smul hp).add
      ((Complex.continuous_ofReal.comp hi).smul hk)
  have hU : Continuous (fun p : A => spin e p.1.1 p.2 (distFactor p.2)) := by
    simp_rw [spin_expand e _ (dist_pos _) (dist_sq _)]
    exact continuous_const.add ((Complex.continuous_ofReal.comp hz).smul hg)
  have ha := ((Complex.continuous_ofReal.comp hd).pow 2).inv₀ (fun p =>
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (dist_pos p.2).ne'))
  exact ha.smul ((((Complex.continuous_ofReal.comp hz).smul hq).sub
    ((hg.mul hq).mul hU.star)).sub (hq.mul hg.star))

theorem continuous_size : Continuous (size (n:=n) (m:=m)) :=
  (continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2).sqrt

theorem continuous_phi (a : Fin n → ℂ) (b : Fin m → ℂ) :
    Continuous (fun x : Vec n m => phi x a b) := continuous_dot continuous_id continuous_const

theorem cont_product {A : Type*} [TopologicalSpace A] {x : A → Fin n → ℂ}
    {y : A → Fin m → ℂ} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun p => Pair.prod (x p) (y p)) :=
  continuous_pi fun i => ((continuous_apply i.1).comp hx).mul ((continuous_apply i.2).comp hy)

end Maximal
end OpenQuantumProblem15
