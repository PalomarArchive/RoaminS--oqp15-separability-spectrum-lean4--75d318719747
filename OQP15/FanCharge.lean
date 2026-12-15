module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanEta
public import OQP15.FanDecision

@[expose] public section

namespace OpenQuantumProblem15

namespace Fan
open OrbitSOS

variable {l u v w r R a n N t T : ℕ} {X Y Z ν τ f H y x D : ℝ}

theorem Bounds.amount (b : Bounds l u v w r R a n X Y Z)
    (ht : val t ≤ τ) (hn : val n ≤ ν) (hx : x^2=(X-Z)*ν/(2*(1/2-(1-X+val a-val n)*Z)))
    (ha : up a u ≤ sqLo (gap l u)+gainL l u r a n)
    (hD : (1/2-X)^2-val a*X+Z*((1-X+val a-val n+val n)*
      (1/2-(1-X+val a-val n)*X)/(1/2-(1-X+val a-val n)*Z))+τ^2+x^2 ≤ D) :
    val (baseL l u r a n+sqLo t+dn (l-R) n) ≤ D := by
  have hh : val (dn (l-R) n) ≤ x^2 := by
    rw [hx]
    apply (le_div_iff₀ (mul_pos (by norm_num) b.beta.2.2.1)).mpr
    have hu := val_lower_mul (val_chop (sub_nonneg.mpr b.hd)
      (by linarith only [b.hR,b.hl] : val l-val R ≤ X-Z)) hn
    linarith only [hu,mul_nonneg (val_nonneg (dn (l-R) n)) (mul_nonneg b.bounds.1.le b.z)]
  rw [val_add,val_add]
  linarith only [hD,b.base ha,hh,b.gains.1,(val_sqLo _).trans (pow_le_pow_left₀ (val_nonneg _) ht 2)]

theorem Bounds.pay (b : Bounds l u v w r R a n X Y Z)
    (hmin : val (hMin l u R a N) ≤ H) (hf : 0 ≤ f)
    (he : (X-Z)^2*f=(2*(1/2-(1-X+val a-val n)*Z)*val (Fan.minor l v w n)*X/val v)*y^2)
    (hD : val (baseL l u r a n+sqLo t+dn (l-R) n) ≤ D) :
    val (boost l u v w r R a n N t T)*y^2 ≤ H*f*D := by
  have hh := column_charge (b.z.trans_lt b.d) b.hu (val_nonneg r) b.hr
    rfl (sub_pos.mpr b.d) (val_pos b.hv') (val_nonneg _) (val_nonneg _)
    b.beta.1 hf he (val_nonneg _) hD (val_nonneg _) hmin
  apply le_trans _ hh
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [boost,val_small]
  exact (min_le_left _ _).trans (val_lower_mul (val_lower_mul le_rfl b.eta) le_rfl)

end Fan
end OpenQuantumProblem15
