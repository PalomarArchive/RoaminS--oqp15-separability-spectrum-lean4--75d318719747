module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.Frontier
public import OQP15.RankThree
public import OQP15.Dimension

@[expose] public section

namespace OpenQuantumProblem15.RankThree

/-- Eliminate both quadratic phase tests and the averaged spectral form. -/
theorem phase_support (a b c u v w t x y z : ℝ)
    (hu : 0 ≤ u) (hv : w ≤ v) (hw : 0 ≤ w)
    (ha : a ≤ 3) (hb : b ≤ 2) (hc : c ≤ b) (hs : a+b+c ≤ 6)
    (hp : ∀ i j k : ℝ, x*i*j+y*i*k+z*j*k ≤ i^2+j^2+k^2)
    (hz : 0 ≤ z) (ht : 0 ≤ t)
    (hu' : u = t*(1+x)) (hv' : v = t*(1+y)) (hw' : w = t*(1+z))
    (hn : u+v+w+6*t = 1)
    (p : 2*(a+b+c)^2 ≤ 3*((a+b+c)^2-6*(a+b+c)+18+
      (a^2-4*a+6)+(b^2-2*b+2)+(c^2-2*c+2)))
    (q : 2*(2*a+b)^2 ≤ 3*((2*a+b)^2-12*(2*a+b)+54+
      4*(a^2-4*a+6)+(b^2-2*b+2))) :
    a*u+b*v+c*w ≤ 1 := by
  obtain ⟨h0,h1,h2⟩ := vertices x y z u v w t hp hz ht hu' hv' hw' hn
  have H := interpolate (a-2) (2-b) (2-c) u v w hu hv hw h0 h1 h2
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith only [p]) (by linarith only [q])
  linarith only [H]

end OpenQuantumProblem15.RankThree

#print axioms OpenQuantumProblem15.refutation_of_witness
#print axioms OpenQuantumProblem15.Bounds.momentContradiction
#print axioms OpenQuantumProblem15.Bounds.rankFourCut
#print axioms OpenQuantumProblem15.Bounds.schmidt_bound
#print axioms OpenQuantumProblem15.Bounds.three_test
#print axioms OpenQuantumProblem15.Bounds.top_four
#print axioms OpenQuantumProblem15.Bounds.dimension_bound
#print axioms OpenQuantumProblem15.RankThree.phase_support
