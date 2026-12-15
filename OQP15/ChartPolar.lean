module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.Chart
public import OQP15.PolarQuadratic

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Compress
open PurityContact

variable {n m : ℕ}

theorem phi_right (v : Vec n m) (x b y) (t : ℂ) :
    phi v x (b+t • y) = phi v x b + t * phi v x y := by
  rw [← contract_dot,← contract_dot,← contract_dot,dotProduct_add,dotProduct_smul,
    smul_eq_mul]

theorem chart_left (v : Vec n m) (x b c y) (t : ℂ) :
    chart v x (b+t • c) y = chart v x b y + t • chart v x c y := by
  have he : skew v x (b+t • c) y = skew v x b y + t • skew v x c y := by
    change phi v x (b+t • c) • y - phi v x y • (b+t • c) =
      (phi v x b • y - phi v x y • b) + t • (phi v x c • y - phi v x y • c)
    rw [phi_right,add_smul,smul_add,smul_sub,smul_smul,smul_smul,smul_smul,mul_comm (phi v x y)]
    abel
  unfold chart
  rw [he]
  ext i
  simp only [Pair.prod,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem chart_right (v : Vec n m) (x b y z) (t : ℂ) :
    chart v x b (y+t • z) = chart v x b y + t • chart v x b z := by
  have he : skew v x b (y+t • z) = skew v x b y + t • skew v x b z := by
    change phi v x b • (y+t • z) - phi v x (y+t • z) • b =
      (phi v x b • y - phi v x y • b) + t • (phi v x b • z - phi v x z • b)
    rw [phi_right,add_smul,smul_add,smul_sub,smul_smul,smul_smul,smul_smul,mul_comm (phi v x b)]
    abel
  unfold chart
  rw [he]
  ext i
  simp only [Pair.prod,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem orthogonal_chart {v : Vec n m} {H : State n m} (hs : FaceSupport v H)
    (hv : EntangledVector v) (hu : star v ⬝ᵥ v = 1) (x b y a c z) :
    pairing H (chart v x b y) (chart v a c z) = 0 := by
  have hd (d w) : pairing H (chart v x d w) (chart v a d w) = 0 := by
    apply polar_quad _ (Pair.prod x (skew v a d w) + Pair.prod a (skew v x d w)) _
      (chart_zero hs hv hu x d w) (chart_zero hs hv hu a d w)
    intro t
    rw [← chart_mix]
    exact chart_zero hs hv hu _ _ _
  have he (w) : pairing H (chart v x b w) (chart v a c w) = 0 := by
    apply linear_isolate _ _ (pairing H (chart v x c w) (chart v a b w)) _
      (hd b w) (hd c w)
    intro t
    have hh := hd (b+t • c) w
    rw [chart_left,chart_left,pair_left,pair_right,pair_right] at hh
    exact hh
  apply linear_isolate _ _ (pairing H (chart v x b z) (chart v a c y)) _ (he y) (he z)
  intro t
  have hh := he (y+t • z)
  rw [chart_right,chart_right,pair_left,pair_right,pair_right] at hh
  exact hh

end Compress
end OpenQuantumProblem15
