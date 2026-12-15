module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.SchmidtTwo

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.Pair

theorem four_phases {ι : Type} (u v : ι → ℂ) :
    dyad (u+v) + dyad (u-v) + dyad (u+Complex.I • v) +
    dyad (u-Complex.I • v) = (4:ℝ) • (dyad u + dyad v) := by
  ext i j
  simp [Complex.real_smul]
  ring_nf
  simp [Complex.I_sq]
  ring

variable {N M : Type} [Fintype N] [Fintype M]
set_option maxHeartbeats 1200000 in
theorem triple_generated (a b e : N → ℂ) (c d f : M → ℂ) :
    Generated (dyad (prod a c - prod b d - prod e f) +
      dyad (prod a d) + dyad (prod b c) + dyad (prod a f) +
      dyad (prod b f) + dyad (prod e c) + dyad (prod e d)) := by
  let g := prod a c - prod b d - prod e f
  let u := prod a d
  let v := prod b c
  have E1 : prod (a+b) (c-d) - prod e f = g-u+v := by
    funext i
    simp [g,u,v,prod]
    ring
  have E2 : prod (a-b) (c+d) - prod e f = g+u-v := by
    funext i
    simp [g,u,v,prod]
    ring
  have E3 : prod (a+Complex.I • b) (c+Complex.I • d) - prod e f =
      g+Complex.I • (u+v) := by
    funext i
    simp [g,u,v,prod]
    ring_nf
    simp [Complex.I_sq]
    ring
  have E4 : prod (a-Complex.I • b) (c-Complex.I • d) - prod e f =
      g-Complex.I • (u+v) := by
    funext i
    simp [g,u,v,prod]
    ring_nf
    simp [Complex.I_sq]
    ring
  have H := (((tile_generated (a+b) e (c-d) f).add
      (tile_generated (a-b) e (c+d) f)).add
      (tile_generated (a+Complex.I • b) e (c+Complex.I • d) f)).add
      (tile_generated (a-Complex.I • b) e (c-Complex.I • d) f)
  unfold tile at H
  rw [E1,E2,E3,E4] at H
  have R : ∀ (x y : N → ℂ) (z : M → ℂ) (t : ℂ),
      prod (x+t • y) z = prod x z + t • prod y z := by
    intros
    funext i
    simp [prod]
    ring
  have S : ∀ (x : N → ℂ) (y z : M → ℂ) (t : ℂ),
      prod x (y+t • z) = prod x y + t • prod x z := by
    intros
    funext i
    simp [prod]
    ring
  have A := four_phases (prod a f) (prod b f)
  have B := four_phases (prod e c) (prod e d)
  have T := dyad_phases g u v
  have K := H.scale (1/4) (by norm_num)
  have R1 := R a b f 1
  have R2 := R a b f (-1)
  have S1 := S e c d 1
  have S2 := S e c d (-1)
  have R3 := R a b f (-Complex.I)
  have S3 := S e c d (-Complex.I)
  simp only [one_smul,neg_smul,← sub_eq_add_neg] at R1 R2 S1 S2 R3 S3
  rw [R1,R2,R a b f Complex.I,R3,S1,S2,S e c d Complex.I,S3] at K
  change Generated (dyad g + dyad u + dyad v + dyad (prod a f) +
    dyad (prod b f) + dyad (prod e c) + dyad (prod e d))
  apply Eq.mp _ K
  congr 1
  rw [show dyad g + dyad u + dyad v + dyad (prod a f) + dyad (prod b f) +
        dyad (prod e c) + dyad (prod e d) =
      (1/4:ℝ) • ((4:ℝ) • (dyad g + dyad u + dyad v) +
        (4:ℝ) • (dyad (prod a f) + dyad (prod b f)) +
        (4:ℝ) • (dyad (prod e c) + dyad (prod e d))) by module,
     ← T,← A,← B]
  module

end OpenQuantumProblem15.Pair
