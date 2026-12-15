module
/- Copyright 2026 Romain Kocupyr
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15.FanCoverage

@[expose] public section

namespace OpenQuantumProblem15

namespace Fan

def coreTree : Slice := .cut 98000000 22463408
  (.t 11231703 (.q 116767157 116767157) (.q 21670065 106397788))

theorem core_check : checked 47000000 53000000 47000000 53000000 0 1000000 1293987
    0 15000000 0 0 0 15000000 0 0 coreTree = true := Eq.refl true

theorem core_outside {x y z : ℝ} (h : Center x y z) : Outside x y z :=
  ⟨47000000,53000000,47000000,53000000,0,1000000,1293987,0,15000000,0,0,0,15000000,0,0,coreTree,h,by decide,by decide,by decide,core_check⟩

end Fan
end OpenQuantumProblem15
