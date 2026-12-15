module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.RigidityBase

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.Rigid

noncomputable def a0 : V := ![1,0,0]
noncomputable def b0 : V := ![0,1,0]
noncomputable def a1 : V := ![1,0,0]
noncomputable def b1 : V := ![0,0,1]
noncomputable def a2 : V := ![0,1,0]
noncomputable def b2 : V := ![1,0,0]
noncomputable def a3 : V := ![0,1,0]
noncomputable def b3 : V := ![0,0,1]
noncomputable def a4 : V := ![0,0,1]
noncomputable def b4 : V := ![1,0,0]
noncomputable def a5 : V := ![0,0,1]
noncomputable def b5 : V := ![0,1,0]
noncomputable def a6 : V := ![1,1,0]
noncomputable def b6 : V := ![1,1,0]
noncomputable def a7 : V := ![1,-1,0]
noncomputable def b7 : V := ![1,-1,0]
noncomputable def a8 : V := ![1,Complex.I,0]
noncomputable def b8 : V := ![1,Complex.I,0]
noncomputable def a9 : V := ![1,-Complex.I,0]
noncomputable def b9 : V := ![1,-Complex.I,0]
noncomputable def a10 : V := ![1,0,1]
noncomputable def b10 : V := ![1,0,1]
noncomputable def a11 : V := ![1,0,-1]
noncomputable def b11 : V := ![1,0,-1]
noncomputable def a12 : V := ![1,0,Complex.I]
noncomputable def b12 : V := ![1,0,Complex.I]
noncomputable def a13 : V := ![1,0,-Complex.I]
noncomputable def b13 : V := ![1,0,-Complex.I]
noncomputable def a14 : V := ![0,1,1]
noncomputable def b14 : V := ![0,1,-1]
noncomputable def a15 : V := ![0,1,-1]
noncomputable def b15 : V := ![0,1,1]
noncomputable def a16 : V := ![0,1,Complex.I]
noncomputable def b16 : V := ![0,1,-Complex.I]
noncomputable def a17 : V := ![0,1,-Complex.I]
noncomputable def b17 : V := ![0,1,Complex.I]

theorem row0_0_0_0 {H : Mat} (hz : ContactZero H a0 b0) :
    (H (0,1) (0,1)).re = 0 := by
    have e := congrArg Complex.re (hz ![1,0,0]).1.1
    norm_num [a0,b0,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row0_0_0_1 {H : Mat} (hz : ContactZero H a0 b0) :
    (H (0,1) (0,1)).im = 0 := by
    have e := congrArg Complex.im (hz ![1,0,0]).1.1
    norm_num [a0,b0,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row0_1_0_0 {H : Mat} (hz : ContactZero H a0 b0) :
    (H (1,1) (0,1)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,1,0]).1.1
    norm_num [a0,b0,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row0_1_0_1 {H : Mat} (hz : ContactZero H a0 b0) :
    (H (1,1) (0,1)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,1,0]).1.1
    norm_num [a0,b0,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row0_1_1_0 {H : Mat} (hz : ContactZero H a0 b0) :
    (H (0,1) (1,1)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,1,0]).1.2
    norm_num [a0,b0,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row0_1_1_1 {H : Mat} (hz : ContactZero H a0 b0) :
    (H (0,1) (1,1)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,1,0]).1.2
    norm_num [a0,b0,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row0_2_0_0 {H : Mat} (hz : ContactZero H a0 b0) :
    (H (2,1) (0,1)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,0,1]).1.1
    norm_num [a0,b0,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row0_2_0_1 {H : Mat} (hz : ContactZero H a0 b0) :
    (H (2,1) (0,1)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,0,1]).1.1
    norm_num [a0,b0,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row0_2_1_0 {H : Mat} (hz : ContactZero H a0 b0) :
    (H (0,1) (2,1)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,0,1]).1.2
    norm_num [a0,b0,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row0_2_1_1 {H : Mat} (hz : ContactZero H a0 b0) :
    (H (0,1) (2,1)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,0,1]).1.2
    norm_num [a0,b0,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row0_3_0_0 {H : Mat} (hz : ContactZero H a0 b0) :
    (H (0,0) (0,1)).re = 0 := by
    have e := congrArg Complex.re (hz ![1,0,0]).2.1
    norm_num [a0,b0,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row0_3_0_1 {H : Mat} (hz : ContactZero H a0 b0) :
    (H (0,0) (0,1)).im = 0 := by
    have e := congrArg Complex.im (hz ![1,0,0]).2.1
    norm_num [a0,b0,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row0_3_1_0 {H : Mat} (hz : ContactZero H a0 b0) :
    (H (0,1) (0,0)).re = 0 := by
    have e := congrArg Complex.re (hz ![1,0,0]).2.2
    norm_num [a0,b0,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row0_3_1_1 {H : Mat} (hz : ContactZero H a0 b0) :
    (H (0,1) (0,0)).im = 0 := by
    have e := congrArg Complex.im (hz ![1,0,0]).2.2
    norm_num [a0,b0,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row0_5_0_0 {H : Mat} (hz : ContactZero H a0 b0) :
    (H (0,2) (0,1)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,0,1]).2.1
    norm_num [a0,b0,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row0_5_0_1 {H : Mat} (hz : ContactZero H a0 b0) :
    (H (0,2) (0,1)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,0,1]).2.1
    norm_num [a0,b0,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row0_5_1_0 {H : Mat} (hz : ContactZero H a0 b0) :
    (H (0,1) (0,2)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,0,1]).2.2
    norm_num [a0,b0,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row0_5_1_1 {H : Mat} (hz : ContactZero H a0 b0) :
    (H (0,1) (0,2)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,0,1]).2.2
    norm_num [a0,b0,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row1_0_0_0 {H : Mat} (hz : ContactZero H a1 b1) :
    (H (0,2) (0,2)).re = 0 := by
    have e := congrArg Complex.re (hz ![1,0,0]).1.1
    norm_num [a1,b1,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row1_0_0_1 {H : Mat} (hz : ContactZero H a1 b1) :
    (H (0,2) (0,2)).im = 0 := by
    have e := congrArg Complex.im (hz ![1,0,0]).1.1
    norm_num [a1,b1,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row1_1_0_0 {H : Mat} (hz : ContactZero H a1 b1) :
    (H (1,2) (0,2)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,1,0]).1.1
    norm_num [a1,b1,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row1_1_0_1 {H : Mat} (hz : ContactZero H a1 b1) :
    (H (1,2) (0,2)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,1,0]).1.1
    norm_num [a1,b1,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row1_1_1_0 {H : Mat} (hz : ContactZero H a1 b1) :
    (H (0,2) (1,2)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,1,0]).1.2
    norm_num [a1,b1,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row1_1_1_1 {H : Mat} (hz : ContactZero H a1 b1) :
    (H (0,2) (1,2)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,1,0]).1.2
    norm_num [a1,b1,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row1_2_0_0 {H : Mat} (hz : ContactZero H a1 b1) :
    (H (2,2) (0,2)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,0,1]).1.1
    norm_num [a1,b1,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row1_2_0_1 {H : Mat} (hz : ContactZero H a1 b1) :
    (H (2,2) (0,2)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,0,1]).1.1
    norm_num [a1,b1,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row1_2_1_0 {H : Mat} (hz : ContactZero H a1 b1) :
    (H (0,2) (2,2)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,0,1]).1.2
    norm_num [a1,b1,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row1_2_1_1 {H : Mat} (hz : ContactZero H a1 b1) :
    (H (0,2) (2,2)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,0,1]).1.2
    norm_num [a1,b1,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row1_3_0_0 {H : Mat} (hz : ContactZero H a1 b1) :
    (H (0,0) (0,2)).re = 0 := by
    have e := congrArg Complex.re (hz ![1,0,0]).2.1
    norm_num [a1,b1,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row1_3_0_1 {H : Mat} (hz : ContactZero H a1 b1) :
    (H (0,0) (0,2)).im = 0 := by
    have e := congrArg Complex.im (hz ![1,0,0]).2.1
    norm_num [a1,b1,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row1_3_1_0 {H : Mat} (hz : ContactZero H a1 b1) :
    (H (0,2) (0,0)).re = 0 := by
    have e := congrArg Complex.re (hz ![1,0,0]).2.2
    norm_num [a1,b1,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row1_3_1_1 {H : Mat} (hz : ContactZero H a1 b1) :
    (H (0,2) (0,0)).im = 0 := by
    have e := congrArg Complex.im (hz ![1,0,0]).2.2
    norm_num [a1,b1,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row2_0_0_0 {H : Mat} (hz : ContactZero H a2 b2) :
    (H (0,0) (1,0)).re = 0 := by
    have e := congrArg Complex.re (hz ![1,0,0]).1.1
    norm_num [a2,b2,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row2_0_0_1 {H : Mat} (hz : ContactZero H a2 b2) :
    (H (0,0) (1,0)).im = 0 := by
    have e := congrArg Complex.im (hz ![1,0,0]).1.1
    norm_num [a2,b2,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row2_0_1_0 {H : Mat} (hz : ContactZero H a2 b2) :
    (H (1,0) (0,0)).re = 0 := by
    have e := congrArg Complex.re (hz ![1,0,0]).1.2
    norm_num [a2,b2,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row2_0_1_1 {H : Mat} (hz : ContactZero H a2 b2) :
    (H (1,0) (0,0)).im = 0 := by
    have e := congrArg Complex.im (hz ![1,0,0]).1.2
    norm_num [a2,b2,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row2_1_0_0 {H : Mat} (hz : ContactZero H a2 b2) :
    (H (1,0) (1,0)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,1,0]).1.1
    norm_num [a2,b2,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row2_1_0_1 {H : Mat} (hz : ContactZero H a2 b2) :
    (H (1,0) (1,0)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,1,0]).1.1
    norm_num [a2,b2,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row2_2_0_0 {H : Mat} (hz : ContactZero H a2 b2) :
    (H (2,0) (1,0)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,0,1]).1.1
    norm_num [a2,b2,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row2_2_0_1 {H : Mat} (hz : ContactZero H a2 b2) :
    (H (2,0) (1,0)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,0,1]).1.1
    norm_num [a2,b2,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row2_2_1_0 {H : Mat} (hz : ContactZero H a2 b2) :
    (H (1,0) (2,0)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,0,1]).1.2
    norm_num [a2,b2,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row2_2_1_1 {H : Mat} (hz : ContactZero H a2 b2) :
    (H (1,0) (2,0)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,0,1]).1.2
    norm_num [a2,b2,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row2_4_0_0 {H : Mat} (hz : ContactZero H a2 b2) :
    (H (1,1) (1,0)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,1,0]).2.1
    norm_num [a2,b2,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row2_4_0_1 {H : Mat} (hz : ContactZero H a2 b2) :
    (H (1,1) (1,0)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,1,0]).2.1
    norm_num [a2,b2,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row2_4_1_0 {H : Mat} (hz : ContactZero H a2 b2) :
    (H (1,0) (1,1)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,1,0]).2.2
    norm_num [a2,b2,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row2_4_1_1 {H : Mat} (hz : ContactZero H a2 b2) :
    (H (1,0) (1,1)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,1,0]).2.2
    norm_num [a2,b2,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row2_5_0_0 {H : Mat} (hz : ContactZero H a2 b2) :
    (H (1,2) (1,0)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,0,1]).2.1
    norm_num [a2,b2,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row2_5_0_1 {H : Mat} (hz : ContactZero H a2 b2) :
    (H (1,2) (1,0)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,0,1]).2.1
    norm_num [a2,b2,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row2_5_1_0 {H : Mat} (hz : ContactZero H a2 b2) :
    (H (1,0) (1,2)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,0,1]).2.2
    norm_num [a2,b2,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row2_5_1_1 {H : Mat} (hz : ContactZero H a2 b2) :
    (H (1,0) (1,2)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,0,1]).2.2
    norm_num [a2,b2,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row3_1_0_0 {H : Mat} (hz : ContactZero H a3 b3) :
    (H (1,2) (1,2)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,1,0]).1.1
    norm_num [a3,b3,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row3_1_0_1 {H : Mat} (hz : ContactZero H a3 b3) :
    (H (1,2) (1,2)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,1,0]).1.1
    norm_num [a3,b3,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row3_2_0_0 {H : Mat} (hz : ContactZero H a3 b3) :
    (H (2,2) (1,2)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,0,1]).1.1
    norm_num [a3,b3,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row3_2_0_1 {H : Mat} (hz : ContactZero H a3 b3) :
    (H (2,2) (1,2)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,0,1]).1.1
    norm_num [a3,b3,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row3_2_1_0 {H : Mat} (hz : ContactZero H a3 b3) :
    (H (1,2) (2,2)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,0,1]).1.2
    norm_num [a3,b3,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row3_2_1_1 {H : Mat} (hz : ContactZero H a3 b3) :
    (H (1,2) (2,2)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,0,1]).1.2
    norm_num [a3,b3,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row3_4_0_0 {H : Mat} (hz : ContactZero H a3 b3) :
    (H (1,1) (1,2)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,1,0]).2.1
    norm_num [a3,b3,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row3_4_0_1 {H : Mat} (hz : ContactZero H a3 b3) :
    (H (1,1) (1,2)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,1,0]).2.1
    norm_num [a3,b3,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row3_4_1_0 {H : Mat} (hz : ContactZero H a3 b3) :
    (H (1,2) (1,1)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,1,0]).2.2
    norm_num [a3,b3,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row3_4_1_1 {H : Mat} (hz : ContactZero H a3 b3) :
    (H (1,2) (1,1)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,1,0]).2.2
    norm_num [a3,b3,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row4_0_0_0 {H : Mat} (hz : ContactZero H a4 b4) :
    (H (0,0) (2,0)).re = 0 := by
    have e := congrArg Complex.re (hz ![1,0,0]).1.1
    norm_num [a4,b4,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row4_0_0_1 {H : Mat} (hz : ContactZero H a4 b4) :
    (H (0,0) (2,0)).im = 0 := by
    have e := congrArg Complex.im (hz ![1,0,0]).1.1
    norm_num [a4,b4,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row4_0_1_0 {H : Mat} (hz : ContactZero H a4 b4) :
    (H (2,0) (0,0)).re = 0 := by
    have e := congrArg Complex.re (hz ![1,0,0]).1.2
    norm_num [a4,b4,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row4_0_1_1 {H : Mat} (hz : ContactZero H a4 b4) :
    (H (2,0) (0,0)).im = 0 := by
    have e := congrArg Complex.im (hz ![1,0,0]).1.2
    norm_num [a4,b4,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row4_2_0_0 {H : Mat} (hz : ContactZero H a4 b4) :
    (H (2,0) (2,0)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,0,1]).1.1
    norm_num [a4,b4,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row4_2_0_1 {H : Mat} (hz : ContactZero H a4 b4) :
    (H (2,0) (2,0)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,0,1]).1.1
    norm_num [a4,b4,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row4_4_0_0 {H : Mat} (hz : ContactZero H a4 b4) :
    (H (2,1) (2,0)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,1,0]).2.1
    norm_num [a4,b4,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row4_4_0_1 {H : Mat} (hz : ContactZero H a4 b4) :
    (H (2,1) (2,0)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,1,0]).2.1
    norm_num [a4,b4,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row4_4_1_0 {H : Mat} (hz : ContactZero H a4 b4) :
    (H (2,0) (2,1)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,1,0]).2.2
    norm_num [a4,b4,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row4_4_1_1 {H : Mat} (hz : ContactZero H a4 b4) :
    (H (2,0) (2,1)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,1,0]).2.2
    norm_num [a4,b4,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row4_5_0_0 {H : Mat} (hz : ContactZero H a4 b4) :
    (H (2,2) (2,0)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,0,1]).2.1
    norm_num [a4,b4,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row4_5_0_1 {H : Mat} (hz : ContactZero H a4 b4) :
    (H (2,2) (2,0)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,0,1]).2.1
    norm_num [a4,b4,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row4_5_1_0 {H : Mat} (hz : ContactZero H a4 b4) :
    (H (2,0) (2,2)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,0,1]).2.2
    norm_num [a4,b4,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row4_5_1_1 {H : Mat} (hz : ContactZero H a4 b4) :
    (H (2,0) (2,2)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,0,1]).2.2
    norm_num [a4,b4,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row5_1_0_0 {H : Mat} (hz : ContactZero H a5 b5) :
    (H (1,1) (2,1)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,1,0]).1.1
    norm_num [a5,b5,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row5_1_0_1 {H : Mat} (hz : ContactZero H a5 b5) :
    (H (1,1) (2,1)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,1,0]).1.1
    norm_num [a5,b5,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row5_1_1_0 {H : Mat} (hz : ContactZero H a5 b5) :
    (H (2,1) (1,1)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,1,0]).1.2
    norm_num [a5,b5,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row5_1_1_1 {H : Mat} (hz : ContactZero H a5 b5) :
    (H (2,1) (1,1)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,1,0]).1.2
    norm_num [a5,b5,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row5_2_0_0 {H : Mat} (hz : ContactZero H a5 b5) :
    (H (2,1) (2,1)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,0,1]).1.1
    norm_num [a5,b5,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row5_2_0_1 {H : Mat} (hz : ContactZero H a5 b5) :
    (H (2,1) (2,1)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,0,1]).1.1
    norm_num [a5,b5,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row5_5_0_0 {H : Mat} (hz : ContactZero H a5 b5) :
    (H (2,2) (2,1)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,0,1]).2.1
    norm_num [a5,b5,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row5_5_0_1 {H : Mat} (hz : ContactZero H a5 b5) :
    (H (2,2) (2,1)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,0,1]).2.1
    norm_num [a5,b5,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row5_5_1_0 {H : Mat} (hz : ContactZero H a5 b5) :
    (H (2,1) (2,2)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,0,1]).2.2
    norm_num [a5,b5,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row5_5_1_1 {H : Mat} (hz : ContactZero H a5 b5) :
    (H (2,1) (2,2)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,0,1]).2.2
    norm_num [a5,b5,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row6_0_0_0 {H : Mat} (hz : ContactZero H a6 b6) :
    (H (0,0) (0,0)).re + (H (0,0) (0,1)).re + (H (0,0) (1,0)).re + (H (0,0) (1,1)).re + (H (0,1) (0,0)).re + (H (0,1) (0,1)).re + (H (0,1) (1,0)).re + (H (0,1) (1,1)).re = 0 := by
    have e := congrArg Complex.re (hz ![1,0,0]).1.1
    norm_num [a6,b6,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row6_0_0_1 {H : Mat} (hz : ContactZero H a6 b6) :
    (H (0,0) (0,0)).im + (H (0,0) (0,1)).im + (H (0,0) (1,0)).im + (H (0,0) (1,1)).im + (H (0,1) (0,0)).im + (H (0,1) (0,1)).im + (H (0,1) (1,0)).im + (H (0,1) (1,1)).im = 0 := by
    have e := congrArg Complex.im (hz ![1,0,0]).1.1
    norm_num [a6,b6,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row6_0_1_0 {H : Mat} (hz : ContactZero H a6 b6) :
    (H (0,0) (0,0)).re + (H (0,0) (0,1)).re + (H (0,1) (0,0)).re + (H (0,1) (0,1)).re + (H (1,0) (0,0)).re + (H (1,0) (0,1)).re + (H (1,1) (0,0)).re + (H (1,1) (0,1)).re = 0 := by
    have e := congrArg Complex.re (hz ![1,0,0]).1.2
    norm_num [a6,b6,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row6_0_1_1 {H : Mat} (hz : ContactZero H a6 b6) :
    (H (0,0) (0,0)).im + (H (0,0) (0,1)).im + (H (0,1) (0,0)).im + (H (0,1) (0,1)).im + (H (1,0) (0,0)).im + (H (1,0) (0,1)).im + (H (1,1) (0,0)).im + (H (1,1) (0,1)).im = 0 := by
    have e := congrArg Complex.im (hz ![1,0,0]).1.2
    norm_num [a6,b6,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row6_1_0_0 {H : Mat} (hz : ContactZero H a6 b6) :
    (H (1,0) (0,0)).re + (H (1,0) (0,1)).re + (H (1,0) (1,0)).re + (H (1,0) (1,1)).re + (H (1,1) (0,0)).re + (H (1,1) (0,1)).re + (H (1,1) (1,0)).re + (H (1,1) (1,1)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,1,0]).1.1
    norm_num [a6,b6,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row6_1_0_1 {H : Mat} (hz : ContactZero H a6 b6) :
    (H (1,0) (0,0)).im + (H (1,0) (0,1)).im + (H (1,0) (1,0)).im + (H (1,0) (1,1)).im + (H (1,1) (0,0)).im + (H (1,1) (0,1)).im + (H (1,1) (1,0)).im + (H (1,1) (1,1)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,1,0]).1.1
    norm_num [a6,b6,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row6_2_0_0 {H : Mat} (hz : ContactZero H a6 b6) :
    (H (2,0) (0,0)).re + (H (2,0) (0,1)).re + (H (2,0) (1,0)).re + (H (2,0) (1,1)).re + (H (2,1) (0,0)).re + (H (2,1) (0,1)).re + (H (2,1) (1,0)).re + (H (2,1) (1,1)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,0,1]).1.1
    norm_num [a6,b6,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row6_2_0_1 {H : Mat} (hz : ContactZero H a6 b6) :
    (H (2,0) (0,0)).im + (H (2,0) (0,1)).im + (H (2,0) (1,0)).im + (H (2,0) (1,1)).im + (H (2,1) (0,0)).im + (H (2,1) (0,1)).im + (H (2,1) (1,0)).im + (H (2,1) (1,1)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,0,1]).1.1
    norm_num [a6,b6,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row6_2_1_0 {H : Mat} (hz : ContactZero H a6 b6) :
    (H (0,0) (2,0)).re + (H (0,0) (2,1)).re + (H (0,1) (2,0)).re + (H (0,1) (2,1)).re + (H (1,0) (2,0)).re + (H (1,0) (2,1)).re + (H (1,1) (2,0)).re + (H (1,1) (2,1)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,0,1]).1.2
    norm_num [a6,b6,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row6_2_1_1 {H : Mat} (hz : ContactZero H a6 b6) :
    (H (0,0) (2,0)).im + (H (0,0) (2,1)).im + (H (0,1) (2,0)).im + (H (0,1) (2,1)).im + (H (1,0) (2,0)).im + (H (1,0) (2,1)).im + (H (1,1) (2,0)).im + (H (1,1) (2,1)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,0,1]).1.2
    norm_num [a6,b6,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row6_3_0_0 {H : Mat} (hz : ContactZero H a6 b6) :
    (H (0,0) (0,0)).re + (H (0,0) (0,1)).re + (H (0,0) (1,0)).re + (H (0,0) (1,1)).re + (H (1,0) (0,0)).re + (H (1,0) (0,1)).re + (H (1,0) (1,0)).re + (H (1,0) (1,1)).re = 0 := by
    have e := congrArg Complex.re (hz ![1,0,0]).2.1
    norm_num [a6,b6,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row6_3_0_1 {H : Mat} (hz : ContactZero H a6 b6) :
    (H (0,0) (0,0)).im + (H (0,0) (0,1)).im + (H (0,0) (1,0)).im + (H (0,0) (1,1)).im + (H (1,0) (0,0)).im + (H (1,0) (0,1)).im + (H (1,0) (1,0)).im + (H (1,0) (1,1)).im = 0 := by
    have e := congrArg Complex.im (hz ![1,0,0]).2.1
    norm_num [a6,b6,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row6_5_0_0 {H : Mat} (hz : ContactZero H a6 b6) :
    (H (0,2) (0,0)).re + (H (0,2) (0,1)).re + (H (0,2) (1,0)).re + (H (0,2) (1,1)).re + (H (1,2) (0,0)).re + (H (1,2) (0,1)).re + (H (1,2) (1,0)).re + (H (1,2) (1,1)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,0,1]).2.1
    norm_num [a6,b6,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row6_5_0_1 {H : Mat} (hz : ContactZero H a6 b6) :
    (H (0,2) (0,0)).im + (H (0,2) (0,1)).im + (H (0,2) (1,0)).im + (H (0,2) (1,1)).im + (H (1,2) (0,0)).im + (H (1,2) (0,1)).im + (H (1,2) (1,0)).im + (H (1,2) (1,1)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,0,1]).2.1
    norm_num [a6,b6,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row6_5_1_0 {H : Mat} (hz : ContactZero H a6 b6) :
    (H (0,0) (0,2)).re + (H (0,0) (1,2)).re + (H (0,1) (0,2)).re + (H (0,1) (1,2)).re + (H (1,0) (0,2)).re + (H (1,0) (1,2)).re + (H (1,1) (0,2)).re + (H (1,1) (1,2)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,0,1]).2.2
    norm_num [a6,b6,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row6_5_1_1 {H : Mat} (hz : ContactZero H a6 b6) :
    (H (0,0) (0,2)).im + (H (0,0) (1,2)).im + (H (0,1) (0,2)).im + (H (0,1) (1,2)).im + (H (1,0) (0,2)).im + (H (1,0) (1,2)).im + (H (1,1) (0,2)).im + (H (1,1) (1,2)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,0,1]).2.2
    norm_num [a6,b6,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row7_2_0_0 {H : Mat} (hz : ContactZero H a7 b7) :
    (H (2,0) (0,0)).re + -(H (2,0) (0,1)).re + -(H (2,0) (1,0)).re + (H (2,0) (1,1)).re + -(H (2,1) (0,0)).re + (H (2,1) (0,1)).re + (H (2,1) (1,0)).re + -(H (2,1) (1,1)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,0,1]).1.1
    norm_num [a7,b7,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row7_2_0_1 {H : Mat} (hz : ContactZero H a7 b7) :
    (H (2,0) (0,0)).im + -(H (2,0) (0,1)).im + -(H (2,0) (1,0)).im + (H (2,0) (1,1)).im + -(H (2,1) (0,0)).im + (H (2,1) (0,1)).im + (H (2,1) (1,0)).im + -(H (2,1) (1,1)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,0,1]).1.1
    norm_num [a7,b7,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row7_2_1_0 {H : Mat} (hz : ContactZero H a7 b7) :
    (H (0,0) (2,0)).re + -(H (0,0) (2,1)).re + -(H (0,1) (2,0)).re + (H (0,1) (2,1)).re + -(H (1,0) (2,0)).re + (H (1,0) (2,1)).re + (H (1,1) (2,0)).re + -(H (1,1) (2,1)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,0,1]).1.2
    norm_num [a7,b7,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row7_2_1_1 {H : Mat} (hz : ContactZero H a7 b7) :
    (H (0,0) (2,0)).im + -(H (0,0) (2,1)).im + -(H (0,1) (2,0)).im + (H (0,1) (2,1)).im + -(H (1,0) (2,0)).im + (H (1,0) (2,1)).im + (H (1,1) (2,0)).im + -(H (1,1) (2,1)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,0,1]).1.2
    norm_num [a7,b7,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row7_5_0_0 {H : Mat} (hz : ContactZero H a7 b7) :
    (H (0,2) (0,0)).re + -(H (0,2) (0,1)).re + -(H (0,2) (1,0)).re + (H (0,2) (1,1)).re + -(H (1,2) (0,0)).re + (H (1,2) (0,1)).re + (H (1,2) (1,0)).re + -(H (1,2) (1,1)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,0,1]).2.1
    norm_num [a7,b7,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row7_5_0_1 {H : Mat} (hz : ContactZero H a7 b7) :
    (H (0,2) (0,0)).im + -(H (0,2) (0,1)).im + -(H (0,2) (1,0)).im + (H (0,2) (1,1)).im + -(H (1,2) (0,0)).im + (H (1,2) (0,1)).im + (H (1,2) (1,0)).im + -(H (1,2) (1,1)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,0,1]).2.1
    norm_num [a7,b7,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row7_5_1_0 {H : Mat} (hz : ContactZero H a7 b7) :
    (H (0,0) (0,2)).re + -(H (0,0) (1,2)).re + -(H (0,1) (0,2)).re + (H (0,1) (1,2)).re + -(H (1,0) (0,2)).re + (H (1,0) (1,2)).re + (H (1,1) (0,2)).re + -(H (1,1) (1,2)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,0,1]).2.2
    norm_num [a7,b7,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row7_5_1_1 {H : Mat} (hz : ContactZero H a7 b7) :
    (H (0,0) (0,2)).im + -(H (0,0) (1,2)).im + -(H (0,1) (0,2)).im + (H (0,1) (1,2)).im + -(H (1,0) (0,2)).im + (H (1,0) (1,2)).im + (H (1,1) (0,2)).im + -(H (1,1) (1,2)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,0,1]).2.2
    norm_num [a7,b7,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row8_0_0_0 {H : Mat} (hz : ContactZero H a8 b8) :
    (H (0,0) (0,0)).re + -(H (0,0) (0,1)).im + -(H (0,0) (1,0)).im + -(H (0,0) (1,1)).re + (H (0,1) (0,0)).im + (H (0,1) (0,1)).re + (H (0,1) (1,0)).re + -(H (0,1) (1,1)).im = 0 := by
    have e := congrArg Complex.re (hz ![1,0,0]).1.1
    norm_num [a8,b8,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row8_0_0_1 {H : Mat} (hz : ContactZero H a8 b8) :
    (H (0,0) (0,0)).im + (H (0,0) (0,1)).re + (H (0,0) (1,0)).re + -(H (0,0) (1,1)).im + -(H (0,1) (0,0)).re + (H (0,1) (0,1)).im + (H (0,1) (1,0)).im + (H (0,1) (1,1)).re = 0 := by
    have e := congrArg Complex.im (hz ![1,0,0]).1.1
    norm_num [a8,b8,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row8_2_0_0 {H : Mat} (hz : ContactZero H a8 b8) :
    (H (2,0) (0,0)).re + -(H (2,0) (0,1)).im + -(H (2,0) (1,0)).im + -(H (2,0) (1,1)).re + (H (2,1) (0,0)).im + (H (2,1) (0,1)).re + (H (2,1) (1,0)).re + -(H (2,1) (1,1)).im = 0 := by
    have e := congrArg Complex.re (hz ![0,0,1]).1.1
    norm_num [a8,b8,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row8_2_0_1 {H : Mat} (hz : ContactZero H a8 b8) :
    (H (2,0) (0,0)).im + (H (2,0) (0,1)).re + (H (2,0) (1,0)).re + -(H (2,0) (1,1)).im + -(H (2,1) (0,0)).re + (H (2,1) (0,1)).im + (H (2,1) (1,0)).im + (H (2,1) (1,1)).re = 0 := by
    have e := congrArg Complex.im (hz ![0,0,1]).1.1
    norm_num [a8,b8,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row8_2_1_0 {H : Mat} (hz : ContactZero H a8 b8) :
    (H (0,0) (2,0)).re + -(H (0,0) (2,1)).im + (H (0,1) (2,0)).im + (H (0,1) (2,1)).re + (H (1,0) (2,0)).im + (H (1,0) (2,1)).re + -(H (1,1) (2,0)).re + (H (1,1) (2,1)).im = 0 := by
    have e := congrArg Complex.re (hz ![0,0,1]).1.2
    norm_num [a8,b8,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row8_2_1_1 {H : Mat} (hz : ContactZero H a8 b8) :
    (H (0,0) (2,0)).im + (H (0,0) (2,1)).re + -(H (0,1) (2,0)).re + (H (0,1) (2,1)).im + -(H (1,0) (2,0)).re + (H (1,0) (2,1)).im + -(H (1,1) (2,0)).im + -(H (1,1) (2,1)).re = 0 := by
    have e := congrArg Complex.im (hz ![0,0,1]).1.2
    norm_num [a8,b8,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row8_5_0_0 {H : Mat} (hz : ContactZero H a8 b8) :
    (H (0,2) (0,0)).re + -(H (0,2) (0,1)).im + -(H (0,2) (1,0)).im + -(H (0,2) (1,1)).re + (H (1,2) (0,0)).im + (H (1,2) (0,1)).re + (H (1,2) (1,0)).re + -(H (1,2) (1,1)).im = 0 := by
    have e := congrArg Complex.re (hz ![0,0,1]).2.1
    norm_num [a8,b8,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row8_5_0_1 {H : Mat} (hz : ContactZero H a8 b8) :
    (H (0,2) (0,0)).im + (H (0,2) (0,1)).re + (H (0,2) (1,0)).re + -(H (0,2) (1,1)).im + -(H (1,2) (0,0)).re + (H (1,2) (0,1)).im + (H (1,2) (1,0)).im + (H (1,2) (1,1)).re = 0 := by
    have e := congrArg Complex.im (hz ![0,0,1]).2.1
    norm_num [a8,b8,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row8_5_1_0 {H : Mat} (hz : ContactZero H a8 b8) :
    (H (0,0) (0,2)).re + -(H (0,0) (1,2)).im + (H (0,1) (0,2)).im + (H (0,1) (1,2)).re + (H (1,0) (0,2)).im + (H (1,0) (1,2)).re + -(H (1,1) (0,2)).re + (H (1,1) (1,2)).im = 0 := by
    have e := congrArg Complex.re (hz ![0,0,1]).2.2
    norm_num [a8,b8,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row8_5_1_1 {H : Mat} (hz : ContactZero H a8 b8) :
    (H (0,0) (0,2)).im + (H (0,0) (1,2)).re + -(H (0,1) (0,2)).re + (H (0,1) (1,2)).im + -(H (1,0) (0,2)).re + (H (1,0) (1,2)).im + -(H (1,1) (0,2)).im + -(H (1,1) (1,2)).re = 0 := by
    have e := congrArg Complex.im (hz ![0,0,1]).2.2
    norm_num [a8,b8,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row9_2_0_0 {H : Mat} (hz : ContactZero H a9 b9) :
    (H (2,0) (0,0)).re + (H (2,0) (0,1)).im + (H (2,0) (1,0)).im + -(H (2,0) (1,1)).re + -(H (2,1) (0,0)).im + (H (2,1) (0,1)).re + (H (2,1) (1,0)).re + (H (2,1) (1,1)).im = 0 := by
    have e := congrArg Complex.re (hz ![0,0,1]).1.1
    norm_num [a9,b9,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row9_2_0_1 {H : Mat} (hz : ContactZero H a9 b9) :
    (H (2,0) (0,0)).im + -(H (2,0) (0,1)).re + -(H (2,0) (1,0)).re + -(H (2,0) (1,1)).im + (H (2,1) (0,0)).re + (H (2,1) (0,1)).im + (H (2,1) (1,0)).im + -(H (2,1) (1,1)).re = 0 := by
    have e := congrArg Complex.im (hz ![0,0,1]).1.1
    norm_num [a9,b9,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row9_2_1_0 {H : Mat} (hz : ContactZero H a9 b9) :
    (H (0,0) (2,0)).re + (H (0,0) (2,1)).im + -(H (0,1) (2,0)).im + (H (0,1) (2,1)).re + -(H (1,0) (2,0)).im + (H (1,0) (2,1)).re + -(H (1,1) (2,0)).re + -(H (1,1) (2,1)).im = 0 := by
    have e := congrArg Complex.re (hz ![0,0,1]).1.2
    norm_num [a9,b9,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row9_2_1_1 {H : Mat} (hz : ContactZero H a9 b9) :
    (H (0,0) (2,0)).im + -(H (0,0) (2,1)).re + (H (0,1) (2,0)).re + (H (0,1) (2,1)).im + (H (1,0) (2,0)).re + (H (1,0) (2,1)).im + -(H (1,1) (2,0)).im + (H (1,1) (2,1)).re = 0 := by
    have e := congrArg Complex.im (hz ![0,0,1]).1.2
    norm_num [a9,b9,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row9_5_0_0 {H : Mat} (hz : ContactZero H a9 b9) :
    (H (0,2) (0,0)).re + (H (0,2) (0,1)).im + (H (0,2) (1,0)).im + -(H (0,2) (1,1)).re + -(H (1,2) (0,0)).im + (H (1,2) (0,1)).re + (H (1,2) (1,0)).re + (H (1,2) (1,1)).im = 0 := by
    have e := congrArg Complex.re (hz ![0,0,1]).2.1
    norm_num [a9,b9,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row9_5_0_1 {H : Mat} (hz : ContactZero H a9 b9) :
    (H (0,2) (0,0)).im + -(H (0,2) (0,1)).re + -(H (0,2) (1,0)).re + -(H (0,2) (1,1)).im + (H (1,2) (0,0)).re + (H (1,2) (0,1)).im + (H (1,2) (1,0)).im + -(H (1,2) (1,1)).re = 0 := by
    have e := congrArg Complex.im (hz ![0,0,1]).2.1
    norm_num [a9,b9,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row9_5_1_0 {H : Mat} (hz : ContactZero H a9 b9) :
    (H (0,0) (0,2)).re + (H (0,0) (1,2)).im + -(H (0,1) (0,2)).im + (H (0,1) (1,2)).re + -(H (1,0) (0,2)).im + (H (1,0) (1,2)).re + -(H (1,1) (0,2)).re + -(H (1,1) (1,2)).im = 0 := by
    have e := congrArg Complex.re (hz ![0,0,1]).2.2
    norm_num [a9,b9,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row9_5_1_1 {H : Mat} (hz : ContactZero H a9 b9) :
    (H (0,0) (0,2)).im + -(H (0,0) (1,2)).re + (H (0,1) (0,2)).re + (H (0,1) (1,2)).im + (H (1,0) (0,2)).re + (H (1,0) (1,2)).im + -(H (1,1) (0,2)).im + (H (1,1) (1,2)).re = 0 := by
    have e := congrArg Complex.im (hz ![0,0,1]).2.2
    norm_num [a9,b9,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row10_0_0_0 {H : Mat} (hz : ContactZero H a10 b10) :
    (H (0,0) (0,0)).re + (H (0,0) (0,2)).re + (H (0,0) (2,0)).re + (H (0,0) (2,2)).re + (H (0,2) (0,0)).re + (H (0,2) (0,2)).re + (H (0,2) (2,0)).re + (H (0,2) (2,2)).re = 0 := by
    have e := congrArg Complex.re (hz ![1,0,0]).1.1
    norm_num [a10,b10,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row10_0_0_1 {H : Mat} (hz : ContactZero H a10 b10) :
    (H (0,0) (0,0)).im + (H (0,0) (0,2)).im + (H (0,0) (2,0)).im + (H (0,0) (2,2)).im + (H (0,2) (0,0)).im + (H (0,2) (0,2)).im + (H (0,2) (2,0)).im + (H (0,2) (2,2)).im = 0 := by
    have e := congrArg Complex.im (hz ![1,0,0]).1.1
    norm_num [a10,b10,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row10_0_1_0 {H : Mat} (hz : ContactZero H a10 b10) :
    (H (0,0) (0,0)).re + (H (0,0) (0,2)).re + (H (0,2) (0,0)).re + (H (0,2) (0,2)).re + (H (2,0) (0,0)).re + (H (2,0) (0,2)).re + (H (2,2) (0,0)).re + (H (2,2) (0,2)).re = 0 := by
    have e := congrArg Complex.re (hz ![1,0,0]).1.2
    norm_num [a10,b10,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row10_0_1_1 {H : Mat} (hz : ContactZero H a10 b10) :
    (H (0,0) (0,0)).im + (H (0,0) (0,2)).im + (H (0,2) (0,0)).im + (H (0,2) (0,2)).im + (H (2,0) (0,0)).im + (H (2,0) (0,2)).im + (H (2,2) (0,0)).im + (H (2,2) (0,2)).im = 0 := by
    have e := congrArg Complex.im (hz ![1,0,0]).1.2
    norm_num [a10,b10,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row10_1_0_0 {H : Mat} (hz : ContactZero H a10 b10) :
    (H (1,0) (0,0)).re + (H (1,0) (0,2)).re + (H (1,0) (2,0)).re + (H (1,0) (2,2)).re + (H (1,2) (0,0)).re + (H (1,2) (0,2)).re + (H (1,2) (2,0)).re + (H (1,2) (2,2)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,1,0]).1.1
    norm_num [a10,b10,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row10_1_0_1 {H : Mat} (hz : ContactZero H a10 b10) :
    (H (1,0) (0,0)).im + (H (1,0) (0,2)).im + (H (1,0) (2,0)).im + (H (1,0) (2,2)).im + (H (1,2) (0,0)).im + (H (1,2) (0,2)).im + (H (1,2) (2,0)).im + (H (1,2) (2,2)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,1,0]).1.1
    norm_num [a10,b10,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row10_1_1_0 {H : Mat} (hz : ContactZero H a10 b10) :
    (H (0,0) (1,0)).re + (H (0,0) (1,2)).re + (H (0,2) (1,0)).re + (H (0,2) (1,2)).re + (H (2,0) (1,0)).re + (H (2,0) (1,2)).re + (H (2,2) (1,0)).re + (H (2,2) (1,2)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,1,0]).1.2
    norm_num [a10,b10,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row10_1_1_1 {H : Mat} (hz : ContactZero H a10 b10) :
    (H (0,0) (1,0)).im + (H (0,0) (1,2)).im + (H (0,2) (1,0)).im + (H (0,2) (1,2)).im + (H (2,0) (1,0)).im + (H (2,0) (1,2)).im + (H (2,2) (1,0)).im + (H (2,2) (1,2)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,1,0]).1.2
    norm_num [a10,b10,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row10_2_0_0 {H : Mat} (hz : ContactZero H a10 b10) :
    (H (2,0) (0,0)).re + (H (2,0) (0,2)).re + (H (2,0) (2,0)).re + (H (2,0) (2,2)).re + (H (2,2) (0,0)).re + (H (2,2) (0,2)).re + (H (2,2) (2,0)).re + (H (2,2) (2,2)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,0,1]).1.1
    norm_num [a10,b10,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row10_2_0_1 {H : Mat} (hz : ContactZero H a10 b10) :
    (H (2,0) (0,0)).im + (H (2,0) (0,2)).im + (H (2,0) (2,0)).im + (H (2,0) (2,2)).im + (H (2,2) (0,0)).im + (H (2,2) (0,2)).im + (H (2,2) (2,0)).im + (H (2,2) (2,2)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,0,1]).1.1
    norm_num [a10,b10,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row10_3_0_0 {H : Mat} (hz : ContactZero H a10 b10) :
    (H (0,0) (0,0)).re + (H (0,0) (0,2)).re + (H (0,0) (2,0)).re + (H (0,0) (2,2)).re + (H (2,0) (0,0)).re + (H (2,0) (0,2)).re + (H (2,0) (2,0)).re + (H (2,0) (2,2)).re = 0 := by
    have e := congrArg Complex.re (hz ![1,0,0]).2.1
    norm_num [a10,b10,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row10_3_0_1 {H : Mat} (hz : ContactZero H a10 b10) :
    (H (0,0) (0,0)).im + (H (0,0) (0,2)).im + (H (0,0) (2,0)).im + (H (0,0) (2,2)).im + (H (2,0) (0,0)).im + (H (2,0) (0,2)).im + (H (2,0) (2,0)).im + (H (2,0) (2,2)).im = 0 := by
    have e := congrArg Complex.im (hz ![1,0,0]).2.1
    norm_num [a10,b10,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row10_4_0_0 {H : Mat} (hz : ContactZero H a10 b10) :
    (H (0,1) (0,0)).re + (H (0,1) (0,2)).re + (H (0,1) (2,0)).re + (H (0,1) (2,2)).re + (H (2,1) (0,0)).re + (H (2,1) (0,2)).re + (H (2,1) (2,0)).re + (H (2,1) (2,2)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,1,0]).2.1
    norm_num [a10,b10,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row10_4_0_1 {H : Mat} (hz : ContactZero H a10 b10) :
    (H (0,1) (0,0)).im + (H (0,1) (0,2)).im + (H (0,1) (2,0)).im + (H (0,1) (2,2)).im + (H (2,1) (0,0)).im + (H (2,1) (0,2)).im + (H (2,1) (2,0)).im + (H (2,1) (2,2)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,1,0]).2.1
    norm_num [a10,b10,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row10_4_1_0 {H : Mat} (hz : ContactZero H a10 b10) :
    (H (0,0) (0,1)).re + (H (0,0) (2,1)).re + (H (0,2) (0,1)).re + (H (0,2) (2,1)).re + (H (2,0) (0,1)).re + (H (2,0) (2,1)).re + (H (2,2) (0,1)).re + (H (2,2) (2,1)).re = 0 := by
    have e := congrArg Complex.re (hz ![0,1,0]).2.2
    norm_num [a10,b10,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row10_4_1_1 {H : Mat} (hz : ContactZero H a10 b10) :
    (H (0,0) (0,1)).im + (H (0,0) (2,1)).im + (H (0,2) (0,1)).im + (H (0,2) (2,1)).im + (H (2,0) (0,1)).im + (H (2,0) (2,1)).im + (H (2,2) (0,1)).im + (H (2,2) (2,1)).im = 0 := by
    have e := congrArg Complex.im (hz ![0,1,0]).2.2
    norm_num [a10,b10,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row12_0_0_0 {H : Mat} (hz : ContactZero H a12 b12) :
    (H (0,0) (0,0)).re + -(H (0,0) (0,2)).im + -(H (0,0) (2,0)).im + -(H (0,0) (2,2)).re + (H (0,2) (0,0)).im + (H (0,2) (0,2)).re + (H (0,2) (2,0)).re + -(H (0,2) (2,2)).im = 0 := by
    have e := congrArg Complex.re (hz ![1,0,0]).1.1
    norm_num [a12,b12,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row12_0_0_1 {H : Mat} (hz : ContactZero H a12 b12) :
    (H (0,0) (0,0)).im + (H (0,0) (0,2)).re + (H (0,0) (2,0)).re + -(H (0,0) (2,2)).im + -(H (0,2) (0,0)).re + (H (0,2) (0,2)).im + (H (0,2) (2,0)).im + (H (0,2) (2,2)).re = 0 := by
    have e := congrArg Complex.im (hz ![1,0,0]).1.1
    norm_num [a12,b12,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row12_1_0_0 {H : Mat} (hz : ContactZero H a12 b12) :
    (H (1,0) (0,0)).re + -(H (1,0) (0,2)).im + -(H (1,0) (2,0)).im + -(H (1,0) (2,2)).re + (H (1,2) (0,0)).im + (H (1,2) (0,2)).re + (H (1,2) (2,0)).re + -(H (1,2) (2,2)).im = 0 := by
    have e := congrArg Complex.re (hz ![0,1,0]).1.1
    norm_num [a12,b12,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row12_1_0_1 {H : Mat} (hz : ContactZero H a12 b12) :
    (H (1,0) (0,0)).im + (H (1,0) (0,2)).re + (H (1,0) (2,0)).re + -(H (1,0) (2,2)).im + -(H (1,2) (0,0)).re + (H (1,2) (0,2)).im + (H (1,2) (2,0)).im + (H (1,2) (2,2)).re = 0 := by
    have e := congrArg Complex.im (hz ![0,1,0]).1.1
    norm_num [a12,b12,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row12_1_1_0 {H : Mat} (hz : ContactZero H a12 b12) :
    (H (0,0) (1,0)).re + -(H (0,0) (1,2)).im + (H (0,2) (1,0)).im + (H (0,2) (1,2)).re + (H (2,0) (1,0)).im + (H (2,0) (1,2)).re + -(H (2,2) (1,0)).re + (H (2,2) (1,2)).im = 0 := by
    have e := congrArg Complex.re (hz ![0,1,0]).1.2
    norm_num [a12,b12,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row12_1_1_1 {H : Mat} (hz : ContactZero H a12 b12) :
    (H (0,0) (1,0)).im + (H (0,0) (1,2)).re + -(H (0,2) (1,0)).re + (H (0,2) (1,2)).im + -(H (2,0) (1,0)).re + (H (2,0) (1,2)).im + -(H (2,2) (1,0)).im + -(H (2,2) (1,2)).re = 0 := by
    have e := congrArg Complex.im (hz ![0,1,0]).1.2
    norm_num [a12,b12,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row12_4_0_0 {H : Mat} (hz : ContactZero H a12 b12) :
    (H (0,1) (0,0)).re + -(H (0,1) (0,2)).im + -(H (0,1) (2,0)).im + -(H (0,1) (2,2)).re + (H (2,1) (0,0)).im + (H (2,1) (0,2)).re + (H (2,1) (2,0)).re + -(H (2,1) (2,2)).im = 0 := by
    have e := congrArg Complex.re (hz ![0,1,0]).2.1
    norm_num [a12,b12,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row12_4_0_1 {H : Mat} (hz : ContactZero H a12 b12) :
    (H (0,1) (0,0)).im + (H (0,1) (0,2)).re + (H (0,1) (2,0)).re + -(H (0,1) (2,2)).im + -(H (2,1) (0,0)).re + (H (2,1) (0,2)).im + (H (2,1) (2,0)).im + (H (2,1) (2,2)).re = 0 := by
    have e := congrArg Complex.im (hz ![0,1,0]).2.1
    norm_num [a12,b12,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row12_4_1_0 {H : Mat} (hz : ContactZero H a12 b12) :
    (H (0,0) (0,1)).re + -(H (0,0) (2,1)).im + (H (0,2) (0,1)).im + (H (0,2) (2,1)).re + (H (2,0) (0,1)).im + (H (2,0) (2,1)).re + -(H (2,2) (0,1)).re + (H (2,2) (2,1)).im = 0 := by
    have e := congrArg Complex.re (hz ![0,1,0]).2.2
    norm_num [a12,b12,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

theorem row12_4_1_1 {H : Mat} (hz : ContactZero H a12 b12) :
    (H (0,0) (0,1)).im + (H (0,0) (2,1)).re + -(H (0,2) (0,1)).re + (H (0,2) (2,1)).im + -(H (2,0) (0,1)).re + (H (2,0) (2,1)).im + -(H (2,2) (0,1)).im + -(H (2,2) (2,1)).re = 0 := by
    have e := congrArg Complex.im (hz ![0,1,0]).2.2
    norm_num [a12,b12,L,Pair.prod,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Complex.star_def,Complex.mul_re,Complex.mul_im] at e
    linarith only [e]

end OpenQuantumProblem15.Rigid
