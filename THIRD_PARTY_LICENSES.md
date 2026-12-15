# Third-Party Licenses & Provenance Attributions

This repository is licensed under the **Apache License, Version 2.0** (see [`LICENSE`](LICENSE)), and incorporates verbatim definitions and ported helper modules from the following open-source repositories, whose original copyright notices and license terms are preserved verbatim in the corresponding source files:

1. **Google DeepMind — `formal-conjectures` (Apache-2.0)**
   - Source: `https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OpenQuantumProblems/15.lean`
   - Used for: Verbatim definitions `IsDensityMatrix`, `partialTranspose`, `IsPPT`, `IsSeparable`, `IsAbsolutelySeparable`, and `IsAbsolutelyPPT` in `Challenge.lean` and `OQP15/VerbatimDefs.lean`.

2. **Wentao Li — `fc-palomar-proofs` / `PALOMAR-2026-12-08-000017` (Apache-2.0)**
   - Source: `https://github.com/VictorLiwentao/fc-palomar-proofs/tree/abdf6f9fd14f158fdee42d91129a158da6b0f23a/FCPalomar/OQP15GurvitsBarnum`
   - Palomar Registry entry: `PALOMAR-2026-12-08-000017` (v1)
   - Used for: Ported to Lean 4.36.0 `module` syntax under `OQP15/GB/` (`OQP15/GB/LICENSE` retained verbatim), supplying the closed Gurvits–Barnum purity ball and the Frobenius block-positivity bound (`GurvitsBarnum.sum_norm_sq_le_trace_sq_of_blockPositive`, reused in Theorem 5 `bp_frobenius_sq_le_trace_sq` and as baseline infrastructure for Phase 1).

3. **Antony Lewis — `cmbant/ppt-gme-three-qubit` (MIT License)**
   - Source: `https://github.com/cmbant/ppt-gme-three-qubit` (`lean/`, commit `256839d8edb9d5acd10131a3b71460b9986c3f87`)
   - Copyright (c) 2026 Antony Lewis
   - Used for: Upstream MIT-licensed Lean 4 Gurvits–Barnum & block-positivity modules carried via `fc-palomar-proofs` into `OQP15/GB/`. Full MIT license headers are preserved in every `OQP15/GB/*.lean` file.

All remaining modules in `OQP15/` (strict Gurvits–Barnum breakthrough `purity_beyond_gurvits_barnum`, singular partial-transpose separability & interior gap `singular_pt_separable` / `appt_entangled_interior_gap`, strict Kondra spectral-ratio extension `spectral_ratio_beyond_kondra`, exact sharp rank-2 two-qutrit threshold $x \le \sqrt{2}$ with Horodecki $2 \times 3$ PPT sufficiency, $S^2$ odd-map zero, 48-sector fan-out kernel certificate, sharpness above $\sqrt{2}$, supporting-witness uniqueness, critical spectral neighborhood, uniform contact-triangle exclusion, linear & superlinear $\Omega(M^2/\log N)$ defect-rank exclusions, and local APPT-breaking filter counterexample) are original work by Romain Kocupyr under Apache-2.0.
