module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.RigidityRows

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.Rigid

def Pattern (H : Mat) : Prop :=
  H (0,0) (0,0) = H (2,2) (2,2) ∧
  H (0,0) (0,1) = 0 ∧
  H (0,0) (0,2) = 0 ∧
  H (0,0) (1,0) = 0 ∧
  H (0,0) (1,1) = 0 ∧
  H (0,0) (1,2) = 0 ∧
  H (0,0) (2,0) = 0 ∧
  H (0,0) (2,1) = 0 ∧
  H (0,0) (2,2) = 0 ∧
  H (0,1) (0,0) = 0 ∧
  H (0,1) (0,1) = 0 ∧
  H (0,1) (0,2) = 0 ∧
  H (0,1) (1,0) = -H (2,2) (2,2) ∧
  H (0,1) (1,1) = 0 ∧
  H (0,1) (1,2) = 0 ∧
  H (0,1) (2,0) = 0 ∧
  H (0,1) (2,1) = 0 ∧
  H (0,1) (2,2) = 0 ∧
  H (0,2) (0,0) = 0 ∧
  H (0,2) (0,1) = 0 ∧
  H (0,2) (0,2) = 0 ∧
  H (0,2) (1,0) = 0 ∧
  H (0,2) (1,1) = 0 ∧
  H (0,2) (1,2) = 0 ∧
  H (0,2) (2,0) = -H (2,2) (2,2) ∧
  H (0,2) (2,1) = 0 ∧
  H (0,2) (2,2) = 0 ∧
  H (1,0) (0,0) = 0 ∧
  H (1,0) (0,1) = -H (2,2) (2,2) ∧
  H (1,0) (0,2) = 0 ∧
  H (1,0) (1,0) = 0 ∧
  H (1,0) (1,1) = 0 ∧
  H (1,0) (1,2) = 0 ∧
  H (1,0) (2,0) = 0 ∧
  H (1,0) (2,1) = 0 ∧
  H (1,0) (2,2) = 0 ∧
  H (1,1) (0,0) = 0 ∧
  H (1,1) (0,1) = 0 ∧
  H (1,1) (0,2) = 0 ∧
  H (1,1) (1,0) = 0 ∧
  H (1,1) (1,1) = H (2,2) (2,2) ∧
  H (1,1) (1,2) = 0 ∧
  H (1,1) (2,0) = 0 ∧
  H (1,1) (2,1) = 0 ∧
  H (1,2) (0,0) = 0 ∧
  H (1,2) (0,1) = 0 ∧
  H (1,2) (0,2) = 0 ∧
  H (1,2) (1,0) = 0 ∧
  H (1,2) (1,1) = 0 ∧
  H (1,2) (1,2) = 0 ∧
  H (1,2) (2,0) = 0 ∧
  H (1,2) (2,2) = 0 ∧
  H (2,0) (0,0) = 0 ∧
  H (2,0) (0,1) = 0 ∧
  H (2,0) (0,2) = -H (2,2) (2,2) ∧
  H (2,0) (1,0) = 0 ∧
  H (2,0) (1,1) = 0 ∧
  H (2,0) (1,2) = 0 ∧
  H (2,0) (2,0) = 0 ∧
  H (2,0) (2,1) = 0 ∧
  H (2,0) (2,2) = 0 ∧
  H (2,1) (0,0) = 0 ∧
  H (2,1) (0,1) = 0 ∧
  H (2,1) (0,2) = 0 ∧
  H (2,1) (1,0) = 0 ∧
  H (2,1) (1,1) = 0 ∧
  H (2,1) (2,0) = 0 ∧
  H (2,1) (2,1) = 0 ∧
  H (2,1) (2,2) = 0 ∧
  H (2,2) (0,0) = 0 ∧
  H (2,2) (0,1) = 0 ∧
  H (2,2) (0,2) = 0 ∧
  H (2,2) (1,0) = 0 ∧
  H (2,2) (1,2) = 0 ∧
  H (2,2) (2,0) = 0 ∧
  H (2,2) (2,1) = 0

set_option maxHeartbeats 12000000 in
theorem pattern {H : Mat}
    (h0 : ContactZero H a0 b0)
    (h1 : ContactZero H a1 b1)
    (h2 : ContactZero H a2 b2)
    (h3 : ContactZero H a3 b3)
    (h4 : ContactZero H a4 b4)
    (h5 : ContactZero H a5 b5)
    (h6 : ContactZero H a6 b6)
    (h7 : ContactZero H a7 b7)
    (h8 : ContactZero H a8 b8)
    (h9 : ContactZero H a9 b9)
    (h10 : ContactZero H a10 b10)
    (_h11 : ContactZero H a11 b11)
    (h12 : ContactZero H a12 b12)
    (_h13 : ContactZero H a13 b13)
    : Pattern H := by
  have trow0_0_0_0 := row0_0_0_0 h0
  have trow0_0_0_1 := row0_0_0_1 h0
  have trow0_1_0_0 := row0_1_0_0 h0
  have trow0_1_0_1 := row0_1_0_1 h0
  have trow0_1_1_0 := row0_1_1_0 h0
  have trow0_1_1_1 := row0_1_1_1 h0
  have trow0_2_0_0 := row0_2_0_0 h0
  have trow0_2_0_1 := row0_2_0_1 h0
  have trow0_2_1_0 := row0_2_1_0 h0
  have trow0_2_1_1 := row0_2_1_1 h0
  have trow0_3_0_0 := row0_3_0_0 h0
  have trow0_3_0_1 := row0_3_0_1 h0
  have trow0_3_1_0 := row0_3_1_0 h0
  have trow0_3_1_1 := row0_3_1_1 h0
  have trow0_5_0_0 := row0_5_0_0 h0
  have trow0_5_0_1 := row0_5_0_1 h0
  have trow0_5_1_0 := row0_5_1_0 h0
  have trow0_5_1_1 := row0_5_1_1 h0
  have trow1_0_0_0 := row1_0_0_0 h1
  have trow1_0_0_1 := row1_0_0_1 h1
  have trow1_1_0_0 := row1_1_0_0 h1
  have trow1_1_0_1 := row1_1_0_1 h1
  have trow1_1_1_0 := row1_1_1_0 h1
  have trow1_1_1_1 := row1_1_1_1 h1
  have trow1_2_0_0 := row1_2_0_0 h1
  have trow1_2_0_1 := row1_2_0_1 h1
  have trow1_2_1_0 := row1_2_1_0 h1
  have trow1_2_1_1 := row1_2_1_1 h1
  have trow1_3_0_0 := row1_3_0_0 h1
  have trow1_3_0_1 := row1_3_0_1 h1
  have trow1_3_1_0 := row1_3_1_0 h1
  have trow1_3_1_1 := row1_3_1_1 h1
  have trow2_0_0_0 := row2_0_0_0 h2
  have trow2_0_0_1 := row2_0_0_1 h2
  have trow2_0_1_0 := row2_0_1_0 h2
  have trow2_0_1_1 := row2_0_1_1 h2
  have trow2_1_0_0 := row2_1_0_0 h2
  have trow2_1_0_1 := row2_1_0_1 h2
  have trow2_2_0_0 := row2_2_0_0 h2
  have trow2_2_0_1 := row2_2_0_1 h2
  have trow2_2_1_0 := row2_2_1_0 h2
  have trow2_2_1_1 := row2_2_1_1 h2
  have trow2_4_0_0 := row2_4_0_0 h2
  have trow2_4_0_1 := row2_4_0_1 h2
  have trow2_4_1_0 := row2_4_1_0 h2
  have trow2_4_1_1 := row2_4_1_1 h2
  have trow2_5_0_0 := row2_5_0_0 h2
  have trow2_5_0_1 := row2_5_0_1 h2
  have trow2_5_1_0 := row2_5_1_0 h2
  have trow2_5_1_1 := row2_5_1_1 h2
  have trow3_1_0_0 := row3_1_0_0 h3
  have trow3_1_0_1 := row3_1_0_1 h3
  have trow3_2_0_0 := row3_2_0_0 h3
  have trow3_2_0_1 := row3_2_0_1 h3
  have trow3_2_1_0 := row3_2_1_0 h3
  have trow3_2_1_1 := row3_2_1_1 h3
  have trow3_4_0_0 := row3_4_0_0 h3
  have trow3_4_0_1 := row3_4_0_1 h3
  have trow3_4_1_0 := row3_4_1_0 h3
  have trow3_4_1_1 := row3_4_1_1 h3
  have trow4_0_0_0 := row4_0_0_0 h4
  have trow4_0_0_1 := row4_0_0_1 h4
  have trow4_0_1_0 := row4_0_1_0 h4
  have trow4_0_1_1 := row4_0_1_1 h4
  have trow4_2_0_0 := row4_2_0_0 h4
  have trow4_2_0_1 := row4_2_0_1 h4
  have trow4_4_0_0 := row4_4_0_0 h4
  have trow4_4_0_1 := row4_4_0_1 h4
  have trow4_4_1_0 := row4_4_1_0 h4
  have trow4_4_1_1 := row4_4_1_1 h4
  have trow4_5_0_0 := row4_5_0_0 h4
  have trow4_5_0_1 := row4_5_0_1 h4
  have trow4_5_1_0 := row4_5_1_0 h4
  have trow4_5_1_1 := row4_5_1_1 h4
  have trow5_1_0_0 := row5_1_0_0 h5
  have trow5_1_0_1 := row5_1_0_1 h5
  have trow5_1_1_0 := row5_1_1_0 h5
  have trow5_1_1_1 := row5_1_1_1 h5
  have trow5_2_0_0 := row5_2_0_0 h5
  have trow5_2_0_1 := row5_2_0_1 h5
  have trow5_5_0_0 := row5_5_0_0 h5
  have trow5_5_0_1 := row5_5_0_1 h5
  have trow5_5_1_0 := row5_5_1_0 h5
  have trow5_5_1_1 := row5_5_1_1 h5
  have trow6_0_0_0 := row6_0_0_0 h6
  have trow6_0_0_1 := row6_0_0_1 h6
  have trow6_0_1_0 := row6_0_1_0 h6
  have trow6_0_1_1 := row6_0_1_1 h6
  have trow6_1_0_0 := row6_1_0_0 h6
  have trow6_1_0_1 := row6_1_0_1 h6
  have trow6_2_0_0 := row6_2_0_0 h6
  have trow6_2_0_1 := row6_2_0_1 h6
  have trow6_2_1_0 := row6_2_1_0 h6
  have trow6_2_1_1 := row6_2_1_1 h6
  have trow6_3_0_0 := row6_3_0_0 h6
  have trow6_3_0_1 := row6_3_0_1 h6
  have trow6_5_0_0 := row6_5_0_0 h6
  have trow6_5_0_1 := row6_5_0_1 h6
  have trow6_5_1_0 := row6_5_1_0 h6
  have trow6_5_1_1 := row6_5_1_1 h6
  have trow7_2_0_0 := row7_2_0_0 h7
  have trow7_2_0_1 := row7_2_0_1 h7
  have trow7_2_1_0 := row7_2_1_0 h7
  have trow7_2_1_1 := row7_2_1_1 h7
  have trow7_5_0_0 := row7_5_0_0 h7
  have trow7_5_0_1 := row7_5_0_1 h7
  have trow7_5_1_0 := row7_5_1_0 h7
  have trow7_5_1_1 := row7_5_1_1 h7
  have trow8_0_0_0 := row8_0_0_0 h8
  have trow8_0_0_1 := row8_0_0_1 h8
  have trow8_2_0_0 := row8_2_0_0 h8
  have trow8_2_0_1 := row8_2_0_1 h8
  have trow8_2_1_0 := row8_2_1_0 h8
  have trow8_2_1_1 := row8_2_1_1 h8
  have trow8_5_0_0 := row8_5_0_0 h8
  have trow8_5_0_1 := row8_5_0_1 h8
  have trow8_5_1_0 := row8_5_1_0 h8
  have trow8_5_1_1 := row8_5_1_1 h8
  have trow9_2_0_0 := row9_2_0_0 h9
  have trow9_2_0_1 := row9_2_0_1 h9
  have trow9_2_1_0 := row9_2_1_0 h9
  have trow9_2_1_1 := row9_2_1_1 h9
  have trow9_5_0_0 := row9_5_0_0 h9
  have trow9_5_0_1 := row9_5_0_1 h9
  have trow9_5_1_0 := row9_5_1_0 h9
  have trow9_5_1_1 := row9_5_1_1 h9
  have trow10_0_0_0 := row10_0_0_0 h10
  have trow10_0_0_1 := row10_0_0_1 h10
  have trow10_0_1_0 := row10_0_1_0 h10
  have trow10_0_1_1 := row10_0_1_1 h10
  have trow10_1_0_0 := row10_1_0_0 h10
  have trow10_1_0_1 := row10_1_0_1 h10
  have trow10_1_1_0 := row10_1_1_0 h10
  have trow10_1_1_1 := row10_1_1_1 h10
  have trow10_2_0_0 := row10_2_0_0 h10
  have trow10_2_0_1 := row10_2_0_1 h10
  have trow10_3_0_0 := row10_3_0_0 h10
  have trow10_3_0_1 := row10_3_0_1 h10
  have trow10_4_0_0 := row10_4_0_0 h10
  have trow10_4_0_1 := row10_4_0_1 h10
  have trow10_4_1_0 := row10_4_1_0 h10
  have trow10_4_1_1 := row10_4_1_1 h10
  have trow12_0_0_0 := row12_0_0_0 h12
  have trow12_0_0_1 := row12_0_0_1 h12
  have trow12_1_0_0 := row12_1_0_0 h12
  have trow12_1_0_1 := row12_1_0_1 h12
  have trow12_1_1_0 := row12_1_1_0 h12
  have trow12_1_1_1 := row12_1_1_1 h12
  have trow12_4_0_0 := row12_4_0_0 h12
  have trow12_4_0_1 := row12_4_0_1 h12
  have trow12_4_1_0 := row12_4_1_0 h12
  have trow12_4_1_1 := row12_4_1_1 h12
  unfold Pattern
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · apply Complex.ext
    · linarith only [trow10_0_1_0, trow1_0_0_0, trow1_3_0_0, trow1_3_1_0, trow10_2_0_0, trow4_2_0_0, trow4_5_0_0, trow4_5_1_0]
    · linarith only [trow10_0_1_1, trow1_0_0_1, trow1_3_0_1, trow1_3_1_1, trow10_2_0_1, trow4_2_0_1, trow4_5_0_1, trow4_5_1_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow0_3_0_0]
    · rw [Complex.zero_im]
      linarith only [trow0_3_0_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow1_3_0_0]
    · rw [Complex.zero_im]
      linarith only [trow1_3_0_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow2_0_0_0]
    · rw [Complex.zero_im]
      linarith only [trow2_0_0_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow2_0_0_0, trow0_3_1_0, trow8_0_0_0, trow0_1_1_1, trow0_3_0_1, trow0_3_1_1, trow2_0_0_1, trow0_3_0_0, trow6_0_0_0, trow0_1_1_0]
    · rw [Complex.zero_im]
      linarith only [trow2_0_0_1, trow0_3_1_1, trow8_0_0_1, trow0_1_1_0, trow0_3_0_0, trow0_3_1_0, trow2_0_0_0, trow0_3_0_1, trow6_0_0_1, trow0_1_1_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow6_5_1_0, trow7_5_1_0, trow8_5_1_1, trow9_5_1_1]
    · rw [Complex.zero_im]
      linarith only [trow6_5_1_1, trow7_5_1_1, trow8_5_1_0, trow9_5_1_0]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow4_0_0_0]
    · rw [Complex.zero_im]
      linarith only [trow4_0_0_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow6_2_1_0, trow7_2_1_0, trow8_2_1_1, trow9_2_1_1]
    · rw [Complex.zero_im]
      linarith only [trow6_2_1_1, trow7_2_1_1, trow8_2_1_0, trow9_2_1_0]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow4_0_0_0, trow1_3_1_0, trow12_0_0_0, trow1_2_1_1, trow1_3_0_1, trow1_3_1_1, trow4_0_0_1, trow1_3_0_0, trow10_0_0_0, trow1_2_1_0]
    · rw [Complex.zero_im]
      linarith only [trow4_0_0_1, trow1_3_1_1, trow12_0_0_1, trow1_2_1_0, trow1_3_0_0, trow1_3_1_0, trow4_0_0_0, trow1_3_0_1, trow10_0_0_1, trow1_2_1_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow0_3_1_0]
    · rw [Complex.zero_im]
      linarith only [trow0_3_1_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow0_0_0_0]
    · rw [Complex.zero_im]
      linarith only [trow0_0_0_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow0_5_1_0]
    · rw [Complex.zero_im]
      linarith only [trow0_5_1_1]
  · apply Complex.ext
    · rw [Complex.neg_re]
      linarith only [trow0_3_1_0, trow6_0_0_0, trow0_1_1_0, trow8_0_0_0, trow0_1_1_1, trow0_3_0_1, trow0_3_1_1, trow2_0_0_1, trow0_3_0_0, trow2_0_0_0, trow10_0_1_0, trow1_0_0_0, trow1_3_0_0, trow1_3_1_0, trow0_0_0_0, trow10_2_0_0, trow4_2_0_0, trow4_5_0_0, trow4_5_1_0]
    · rw [Complex.neg_im]
      linarith only [trow0_3_1_1, trow6_0_0_1, trow0_1_1_1, trow8_0_0_1, trow0_1_1_0, trow0_3_0_0, trow0_3_1_0, trow2_0_0_0, trow0_3_0_1, trow2_0_0_1, trow10_0_1_1, trow1_0_0_1, trow1_3_0_1, trow1_3_1_1, trow0_0_0_1, trow10_2_0_1, trow4_2_0_1, trow4_5_0_1, trow4_5_1_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow0_1_1_0]
    · rw [Complex.zero_im]
      linarith only [trow0_1_1_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow7_5_1_0, trow1_3_0_0, trow2_5_1_0, trow6_5_1_0, trow9_5_1_0, trow8_5_1_0]
    · rw [Complex.zero_im]
      linarith only [trow7_5_1_1, trow1_3_0_1, trow2_5_1_1, trow6_5_1_1, trow9_5_1_1, trow8_5_1_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow8_2_1_1, trow2_2_1_0, trow5_1_0_0, trow6_2_1_0, trow7_2_1_0, trow9_2_1_1]
    · rw [Complex.zero_im]
      linarith only [trow8_2_1_0, trow2_2_1_1, trow5_1_0_1, trow6_2_1_1, trow7_2_1_1, trow9_2_1_0]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow0_2_1_0]
    · rw [Complex.zero_im]
      linarith only [trow0_2_1_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow10_4_0_0, trow0_5_1_0, trow5_5_1_0, trow8_2_0_1, trow6_2_0_0, trow7_2_0_0, trow9_2_0_1, trow8_2_1_1, trow2_2_1_0, trow5_1_0_0, trow6_2_1_0, trow7_2_1_0, trow9_2_1_1, trow12_4_0_0, trow0_5_1_1, trow5_5_1_1, trow8_2_0_0, trow6_2_0_1, trow7_2_0_1, trow9_2_0_0, trow8_2_1_0, trow2_2_1_1, trow5_1_0_1, trow6_2_1_1, trow7_2_1_1, trow9_2_1_0]
    · rw [Complex.zero_im]
      linarith only [trow10_4_0_1, trow0_5_1_1, trow5_5_1_1, trow8_2_0_0, trow6_2_0_1, trow7_2_0_1, trow9_2_0_0, trow8_2_1_0, trow2_2_1_1, trow5_1_0_1, trow6_2_1_1, trow7_2_1_1, trow9_2_1_0, trow12_4_0_1, trow0_5_1_0, trow5_5_1_0, trow8_2_0_1, trow6_2_0_0, trow7_2_0_0, trow9_2_0_1, trow8_2_1_1, trow2_2_1_0, trow5_1_0_0, trow6_2_1_0, trow7_2_1_0, trow9_2_1_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow1_3_1_0]
    · rw [Complex.zero_im]
      linarith only [trow1_3_1_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow0_5_0_0]
    · rw [Complex.zero_im]
      linarith only [trow0_5_0_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow1_0_0_0]
    · rw [Complex.zero_im]
      linarith only [trow1_0_0_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow6_5_0_0, trow0_5_0_0, trow3_4_1_0, trow7_5_0_0, trow8_5_0_1, trow9_5_0_1]
    · rw [Complex.zero_im]
      linarith only [trow6_5_0_1, trow0_5_0_1, trow3_4_1_1, trow7_5_0_1, trow8_5_0_0, trow9_5_0_0]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow7_5_0_0, trow6_5_0_0, trow9_5_0_0, trow8_5_0_0]
    · rw [Complex.zero_im]
      linarith only [trow7_5_0_1, trow6_5_0_1, trow9_5_0_1, trow8_5_0_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow1_1_1_0]
    · rw [Complex.zero_im]
      linarith only [trow1_1_1_1]
  · apply Complex.ext
    · rw [Complex.neg_re]
      linarith only [trow1_3_1_0, trow10_0_0_0, trow1_2_1_0, trow10_2_0_0, trow4_5_0_0, trow12_0_0_0, trow1_2_1_1, trow1_3_0_1, trow1_3_1_1, trow4_0_0_1, trow10_0_1_0, trow1_3_0_0, trow4_2_0_0, trow4_5_1_0, trow4_0_0_0]
    · rw [Complex.neg_im]
      linarith only [trow1_3_1_1, trow10_0_0_1, trow1_2_1_1, trow10_2_0_1, trow4_5_0_1, trow12_0_0_1, trow1_2_1_0, trow1_3_0_0, trow1_3_1_0, trow4_0_0_0, trow10_0_1_1, trow1_3_0_1, trow4_2_0_1, trow4_5_1_1, trow4_0_0_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow10_4_1_0, trow0_3_0_0, trow0_5_0_0, trow4_4_1_0, trow5_5_0_0, trow6_2_0_0, trow2_2_0_0, trow5_1_1_0, trow7_2_0_0, trow8_2_0_1, trow9_2_0_1, trow6_2_1_0, trow7_2_1_0, trow8_2_1_1, trow9_2_1_1, trow12_4_1_0, trow0_5_0_1, trow5_5_0_1, trow6_2_0_1, trow2_2_0_1, trow5_1_1_1, trow7_2_0_1, trow8_2_0_0, trow9_2_0_0, trow6_2_1_1, trow7_2_1_1, trow8_2_1_0, trow9_2_1_0]
    · rw [Complex.zero_im]
      linarith only [trow10_4_1_1, trow0_3_0_1, trow0_5_0_1, trow4_4_1_1, trow5_5_0_1, trow6_2_0_1, trow2_2_0_1, trow5_1_1_1, trow7_2_0_1, trow8_2_0_0, trow9_2_0_0, trow6_2_1_1, trow7_2_1_1, trow8_2_1_0, trow9_2_1_0, trow12_4_1_1, trow0_5_0_0, trow5_5_0_0, trow6_2_0_0, trow2_2_0_0, trow5_1_1_0, trow7_2_0_0, trow8_2_0_1, trow9_2_0_1, trow6_2_1_0, trow7_2_1_0, trow8_2_1_1, trow9_2_1_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow1_2_1_0]
    · rw [Complex.zero_im]
      linarith only [trow1_2_1_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow2_0_1_0]
    · rw [Complex.zero_im]
      linarith only [trow2_0_1_1]
  · apply Complex.ext
    · rw [Complex.neg_re]
      linarith only [trow2_0_1_0, trow2_1_0_0, trow2_4_1_0, trow8_0_0_0, trow0_1_1_1, trow0_3_0_1, trow0_3_1_1, trow2_0_0_1, trow0_3_0_0, trow0_3_1_0, trow2_0_0_0, trow6_3_0_0, trow6_0_0_0, trow0_1_1_0, trow10_0_1_0, trow1_0_0_0, trow1_3_0_0, trow1_3_1_0, trow10_2_0_0, trow4_2_0_0, trow4_5_0_0, trow4_5_1_0]
    · rw [Complex.neg_im]
      linarith only [trow2_0_1_1, trow2_1_0_1, trow2_4_1_1, trow8_0_0_1, trow0_1_1_0, trow0_3_0_0, trow0_3_1_0, trow2_0_0_0, trow0_3_0_1, trow0_3_1_1, trow2_0_0_1, trow6_3_0_1, trow6_0_0_1, trow0_1_1_1, trow10_0_1_1, trow1_0_0_1, trow1_3_0_1, trow1_3_1_1, trow10_2_0_1, trow4_2_0_1, trow4_5_0_1, trow4_5_1_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow8_5_1_1, trow0_5_1_0, trow3_4_0_0, trow6_5_1_0, trow7_5_1_0, trow9_5_1_1]
    · rw [Complex.zero_im]
      linarith only [trow8_5_1_0, trow0_5_1_1, trow3_4_0_1, trow6_5_1_1, trow7_5_1_1, trow9_5_1_0]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow2_1_0_0]
    · rw [Complex.zero_im]
      linarith only [trow2_1_0_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow2_4_1_0]
    · rw [Complex.zero_im]
      linarith only [trow2_4_1_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow2_5_1_0]
    · rw [Complex.zero_im]
      linarith only [trow2_5_1_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow2_2_1_0]
    · rw [Complex.zero_im]
      linarith only [trow2_2_1_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow7_2_1_0, trow0_2_1_0, trow4_0_0_0, trow6_2_1_0, trow9_2_1_0, trow8_2_1_0]
    · rw [Complex.zero_im]
      linarith only [trow7_2_1_1, trow0_2_1_1, trow4_0_0_1, trow6_2_1_1, trow9_2_1_1, trow8_2_1_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow10_1_0_0, trow2_2_1_0, trow3_2_1_0, trow8_5_0_1, trow6_5_0_0, trow7_5_0_0, trow9_5_0_1, trow8_5_1_1, trow0_5_1_0, trow3_4_0_0, trow6_5_1_0, trow7_5_1_0, trow9_5_1_1, trow12_1_0_0, trow2_2_1_1, trow3_2_1_1, trow8_5_0_0, trow6_5_0_1, trow7_5_0_1, trow9_5_0_0, trow8_5_1_0, trow0_5_1_1, trow3_4_0_1, trow6_5_1_1, trow7_5_1_1, trow9_5_1_0]
    · rw [Complex.zero_im]
      linarith only [trow10_1_0_1, trow2_2_1_1, trow3_2_1_1, trow8_5_0_0, trow6_5_0_1, trow7_5_0_1, trow9_5_0_0, trow8_5_1_0, trow0_5_1_1, trow3_4_0_1, trow6_5_1_1, trow7_5_1_1, trow9_5_1_0, trow12_1_0_1, trow2_2_1_0, trow3_2_1_0, trow8_5_0_1, trow6_5_0_0, trow7_5_0_0, trow9_5_0_1, trow8_5_1_1, trow0_5_1_0, trow3_4_0_0, trow6_5_1_0, trow7_5_1_0, trow9_5_1_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow8_0_0_0, trow0_1_1_1, trow0_3_0_1, trow0_3_1_1, trow2_0_0_1, trow0_3_0_0, trow0_3_1_0, trow6_0_1_0, trow2_1_0_0, trow2_4_1_0, trow2_0_0_0, trow6_3_0_0, trow0_0_0_0, trow0_1_0_0, trow6_0_0_0, trow0_1_1_0]
    · rw [Complex.zero_im]
      linarith only [trow8_0_0_1, trow0_1_1_0, trow0_3_0_0, trow0_3_1_0, trow2_0_0_0, trow0_3_0_1, trow0_3_1_1, trow6_0_1_1, trow2_1_0_1, trow2_4_1_1, trow2_0_0_1, trow6_3_0_1, trow0_0_0_1, trow0_1_0_1, trow6_0_0_1, trow0_1_1_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow0_1_0_0]
    · rw [Complex.zero_im]
      linarith only [trow0_1_0_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow9_5_1_0, trow8_5_1_0, trow7_5_1_0, trow6_5_1_0]
    · rw [Complex.zero_im]
      linarith only [trow9_5_1_1, trow8_5_1_1, trow7_5_1_1, trow6_5_1_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow2_4_0_0]
    · rw [Complex.zero_im]
      linarith only [trow2_4_0_1]
  · apply Complex.ext
    · linarith only [trow10_0_1_0, trow1_0_0_0, trow1_3_0_0, trow1_3_1_0, trow0_0_0_0, trow0_3_0_0, trow0_3_1_0, trow6_0_1_0, trow6_1_0_0, trow2_1_0_0, trow2_4_0_0, trow2_4_1_0, trow10_2_0_0, trow4_2_0_0, trow4_5_0_0, trow4_5_1_0]
    · linarith only [trow10_0_1_1, trow1_0_0_1, trow1_3_0_1, trow1_3_1_1, trow0_0_0_1, trow0_3_0_1, trow0_3_1_1, trow6_0_1_1, trow6_1_0_1, trow2_1_0_1, trow2_4_0_1, trow2_4_1_1, trow10_2_0_1, trow4_2_0_1, trow4_5_0_1, trow4_5_1_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow3_4_0_0]
    · rw [Complex.zero_im]
      linarith only [trow3_4_0_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow9_2_1_0, trow8_2_1_0, trow7_2_1_0, trow6_2_1_0]
    · rw [Complex.zero_im]
      linarith only [trow9_2_1_1, trow8_2_1_1, trow7_2_1_1, trow6_2_1_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow5_1_0_0]
    · rw [Complex.zero_im]
      linarith only [trow5_1_0_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow8_5_0_1, trow6_5_0_0, trow7_5_0_0, trow9_5_0_1]
    · rw [Complex.zero_im]
      linarith only [trow8_5_0_0, trow6_5_0_1, trow7_5_0_1, trow9_5_0_0]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow9_5_0_0, trow1_3_1_0, trow2_5_0_0, trow8_5_0_0, trow7_5_0_0, trow6_5_0_0]
    · rw [Complex.zero_im]
      linarith only [trow9_5_0_1, trow1_3_1_1, trow2_5_0_1, trow8_5_0_1, trow7_5_0_1, trow6_5_0_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow1_1_0_0]
    · rw [Complex.zero_im]
      linarith only [trow1_1_0_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow2_5_0_0]
    · rw [Complex.zero_im]
      linarith only [trow2_5_0_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow3_4_1_0]
    · rw [Complex.zero_im]
      linarith only [trow3_4_1_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow3_1_0_0]
    · rw [Complex.zero_im]
      linarith only [trow3_1_0_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow12_1_0_0, trow1_1_0_0, trow2_0_1_0, trow2_2_1_1, trow3_2_1_1, trow8_5_0_0, trow6_5_0_1, trow7_5_0_1, trow9_5_0_0, trow8_5_1_0, trow0_5_1_1, trow3_4_0_1, trow6_5_1_1, trow7_5_1_1, trow9_5_1_0, trow10_1_0_0, trow2_2_1_0, trow3_2_1_0, trow8_5_0_1, trow6_5_0_0, trow7_5_0_0, trow9_5_0_1, trow8_5_1_1, trow0_5_1_0, trow3_4_0_0, trow6_5_1_0, trow7_5_1_0, trow9_5_1_1]
    · rw [Complex.zero_im]
      linarith only [trow12_1_0_1, trow1_1_0_1, trow2_0_1_1, trow2_2_1_0, trow3_2_1_0, trow8_5_0_1, trow6_5_0_0, trow7_5_0_0, trow9_5_0_1, trow8_5_1_1, trow0_5_1_0, trow3_4_0_0, trow6_5_1_0, trow7_5_1_0, trow9_5_1_1, trow10_1_0_1, trow2_2_1_1, trow3_2_1_1, trow8_5_0_0, trow6_5_0_1, trow7_5_0_1, trow9_5_0_0, trow8_5_1_0, trow0_5_1_1, trow3_4_0_1, trow6_5_1_1, trow7_5_1_1, trow9_5_1_0]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow3_2_1_0]
    · rw [Complex.zero_im]
      linarith only [trow3_2_1_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow4_0_1_0]
    · rw [Complex.zero_im]
      linarith only [trow4_0_1_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow6_2_0_0, trow2_2_0_0, trow5_1_1_0, trow7_2_0_0, trow8_2_0_1, trow9_2_0_1]
    · rw [Complex.zero_im]
      linarith only [trow6_2_0_1, trow2_2_0_1, trow5_1_1_1, trow7_2_0_1, trow8_2_0_0, trow9_2_0_0]
  · apply Complex.ext
    · rw [Complex.neg_re]
      linarith only [trow10_2_0_0, trow4_0_1_0, trow4_2_0_0, trow4_5_0_0, trow4_5_1_0, trow12_0_0_0, trow1_2_1_1, trow1_3_0_1, trow1_3_1_1, trow4_0_0_1, trow10_0_1_0, trow1_3_0_0, trow1_3_1_0, trow4_0_0_0, trow10_3_0_0, trow1_0_0_0, trow10_0_0_0, trow1_2_1_0]
    · rw [Complex.neg_im]
      linarith only [trow10_2_0_1, trow4_0_1_1, trow4_2_0_1, trow4_5_0_1, trow4_5_1_1, trow12_0_0_1, trow1_2_1_0, trow1_3_0_0, trow1_3_1_0, trow4_0_0_0, trow10_0_1_1, trow1_3_0_1, trow1_3_1_1, trow4_0_0_1, trow10_3_0_1, trow1_0_0_1, trow10_0_0_1, trow1_2_1_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow2_2_0_0]
    · rw [Complex.zero_im]
      linarith only [trow2_2_0_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow7_2_0_0, trow6_2_0_0, trow9_2_0_0, trow8_2_0_0]
    · rw [Complex.zero_im]
      linarith only [trow7_2_0_1, trow6_2_0_1, trow9_2_0_1, trow8_2_0_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow10_1_1_0, trow1_1_1_0, trow2_0_0_0, trow2_2_0_0, trow3_2_0_0, trow6_5_0_0, trow0_5_0_0, trow3_4_1_0, trow7_5_0_0, trow8_5_0_1, trow9_5_0_1, trow6_5_1_0, trow7_5_1_0, trow8_5_1_1, trow9_5_1_1, trow12_1_1_0, trow2_2_0_1, trow3_2_0_1, trow6_5_0_1, trow0_5_0_1, trow3_4_1_1, trow7_5_0_1, trow8_5_0_0, trow9_5_0_0, trow6_5_1_1, trow7_5_1_1, trow8_5_1_0, trow9_5_1_0]
    · rw [Complex.zero_im]
      linarith only [trow10_1_1_1, trow1_1_1_1, trow2_0_0_1, trow2_2_0_1, trow3_2_0_1, trow6_5_0_1, trow0_5_0_1, trow3_4_1_1, trow7_5_0_1, trow8_5_0_0, trow9_5_0_0, trow6_5_1_1, trow7_5_1_1, trow8_5_1_0, trow9_5_1_0, trow12_1_1_1, trow2_2_0_0, trow3_2_0_0, trow6_5_0_0, trow0_5_0_0, trow3_4_1_0, trow7_5_0_0, trow8_5_0_1, trow9_5_0_1, trow6_5_1_0, trow7_5_1_0, trow8_5_1_1, trow9_5_1_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow4_2_0_0]
    · rw [Complex.zero_im]
      linarith only [trow4_2_0_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow4_4_1_0]
    · rw [Complex.zero_im]
      linarith only [trow4_4_1_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow4_5_1_0]
    · rw [Complex.zero_im]
      linarith only [trow4_5_1_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow8_2_0_1, trow6_2_0_0, trow7_2_0_0, trow9_2_0_1]
    · rw [Complex.zero_im]
      linarith only [trow8_2_0_0, trow6_2_0_1, trow7_2_0_1, trow9_2_0_0]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow0_2_0_0]
    · rw [Complex.zero_im]
      linarith only [trow0_2_0_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow12_4_0_0, trow0_3_1_0, trow0_5_1_1, trow4_4_0_0, trow5_5_1_1, trow8_2_0_0, trow6_2_0_1, trow7_2_0_1, trow9_2_0_0, trow8_2_1_0, trow2_2_1_1, trow5_1_0_1, trow6_2_1_1, trow7_2_1_1, trow9_2_1_0, trow10_4_0_0, trow0_5_1_0, trow5_5_1_0, trow8_2_0_1, trow6_2_0_0, trow7_2_0_0, trow9_2_0_1, trow8_2_1_1, trow2_2_1_0, trow5_1_0_0, trow6_2_1_0, trow7_2_1_0, trow9_2_1_1]
    · rw [Complex.zero_im]
      linarith only [trow12_4_0_1, trow0_3_1_1, trow0_5_1_0, trow4_4_0_1, trow5_5_1_0, trow8_2_0_1, trow6_2_0_0, trow7_2_0_0, trow9_2_0_1, trow8_2_1_1, trow2_2_1_0, trow5_1_0_0, trow6_2_1_0, trow7_2_1_0, trow9_2_1_1, trow10_4_0_1, trow0_5_1_1, trow5_5_1_1, trow8_2_0_0, trow6_2_0_1, trow7_2_0_1, trow9_2_0_0, trow8_2_1_0, trow2_2_1_1, trow5_1_0_1, trow6_2_1_1, trow7_2_1_1, trow9_2_1_0]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow9_2_0_0, trow0_2_0_0, trow4_0_1_0, trow8_2_0_0, trow7_2_0_0, trow6_2_0_0]
    · rw [Complex.zero_im]
      linarith only [trow9_2_0_1, trow0_2_0_1, trow4_0_1_1, trow8_2_0_1, trow7_2_0_1, trow6_2_0_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow5_1_1_0]
    · rw [Complex.zero_im]
      linarith only [trow5_1_1_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow4_4_0_0]
    · rw [Complex.zero_im]
      linarith only [trow4_4_0_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow5_2_0_0]
    · rw [Complex.zero_im]
      linarith only [trow5_2_0_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow5_5_1_0]
    · rw [Complex.zero_im]
      linarith only [trow5_5_1_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow12_0_0_0, trow1_2_1_1, trow1_3_0_1, trow1_3_1_1, trow4_0_0_1, trow10_0_1_0, trow1_3_0_0, trow1_3_1_0, trow4_2_0_0, trow4_5_1_0, trow4_0_0_0, trow10_3_0_0, trow1_0_0_0, trow1_2_0_0, trow10_0_0_0, trow1_2_1_0]
    · rw [Complex.zero_im]
      linarith only [trow12_0_0_1, trow1_2_1_0, trow1_3_0_0, trow1_3_1_0, trow4_0_0_0, trow10_0_1_1, trow1_3_0_1, trow1_3_1_1, trow4_2_0_1, trow4_5_1_1, trow4_0_0_1, trow10_3_0_1, trow1_0_0_1, trow1_2_0_1, trow10_0_0_1, trow1_2_1_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow12_4_1_0, trow0_5_0_1, trow5_5_0_1, trow6_2_0_1, trow2_2_0_1, trow5_1_1_1, trow7_2_0_1, trow8_2_0_0, trow9_2_0_0, trow6_2_1_1, trow7_2_1_1, trow8_2_1_0, trow9_2_1_0, trow10_4_1_0, trow0_5_0_0, trow5_5_0_0, trow6_2_0_0, trow2_2_0_0, trow5_1_1_0, trow7_2_0_0, trow8_2_0_1, trow9_2_0_1, trow6_2_1_0, trow7_2_1_0, trow8_2_1_1, trow9_2_1_1]
    · rw [Complex.zero_im]
      linarith only [trow12_4_1_1, trow0_5_0_0, trow5_5_0_0, trow6_2_0_0, trow2_2_0_0, trow5_1_1_0, trow7_2_0_0, trow8_2_0_1, trow9_2_0_1, trow6_2_1_0, trow7_2_1_0, trow8_2_1_1, trow9_2_1_1, trow10_4_1_1, trow0_5_0_1, trow5_5_0_1, trow6_2_0_1, trow2_2_0_1, trow5_1_1_1, trow7_2_0_1, trow8_2_0_0, trow9_2_0_0, trow6_2_1_1, trow7_2_1_1, trow8_2_1_0, trow9_2_1_0]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow1_2_0_0]
    · rw [Complex.zero_im]
      linarith only [trow1_2_0_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow12_1_1_0, trow2_2_0_1, trow3_2_0_1, trow6_5_0_1, trow0_5_0_1, trow3_4_1_1, trow7_5_0_1, trow8_5_0_0, trow9_5_0_0, trow6_5_1_1, trow7_5_1_1, trow8_5_1_0, trow9_5_1_0, trow10_1_1_0, trow2_2_0_0, trow3_2_0_0, trow6_5_0_0, trow0_5_0_0, trow3_4_1_0, trow7_5_0_0, trow8_5_0_1, trow9_5_0_1, trow6_5_1_0, trow7_5_1_0, trow8_5_1_1, trow9_5_1_1]
    · rw [Complex.zero_im]
      linarith only [trow12_1_1_1, trow2_2_0_0, trow3_2_0_0, trow6_5_0_0, trow0_5_0_0, trow3_4_1_0, trow7_5_0_0, trow8_5_0_1, trow9_5_0_1, trow6_5_1_0, trow7_5_1_0, trow8_5_1_1, trow9_5_1_1, trow10_1_1_1, trow2_2_0_1, trow3_2_0_1, trow6_5_0_1, trow0_5_0_1, trow3_4_1_1, trow7_5_0_1, trow8_5_0_0, trow9_5_0_0, trow6_5_1_1, trow7_5_1_1, trow8_5_1_0, trow9_5_1_0]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow3_2_0_0]
    · rw [Complex.zero_im]
      linarith only [trow3_2_0_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow4_5_0_0]
    · rw [Complex.zero_im]
      linarith only [trow4_5_0_1]
  · apply Complex.ext
    · rw [Complex.zero_re]
      linarith only [trow5_5_0_0]
    · rw [Complex.zero_im]
      linarith only [trow5_5_0_1]

end OpenQuantumProblem15.Rigid
