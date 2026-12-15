# OQP 15 — Trusted Computing Base (TCB)

- **Lean toolchain & dependencies:** Lean `v4.36.0` with Mathlib pinned to commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`lake-manifest.json`).
- **Verbatim definitions:** `IsDensityMatrix`, `partialTranspose`, `IsPPT`, `IsSeparable`, `IsAbsolutelySeparable`, and `IsAbsolutelyPPT` match `google-deepmind/formal-conjectures` (`FormalConjectures/OpenQuantumProblems/15.lean`, Apache-2.0) verbatim (`OQP15/VerbatimDefs.lean` & `Challenge.lean`).
- **Permitted kernel axioms:** `propext`, `Classical.choice`, and `Quot.sound` exclusively (`bad_axioms = {}`, `forbidden_hits = []`).
- **Checked proof surface:** All 361 proof modules (`Solution.lean`, `OQP15.lean`, `OQP15/**/*.lean`, 96,646 lines, 100 % Lean 4.36 `module` P1) contain **zero `sorry`**, **zero `admit`**, **zero `axiom`**, **zero `native_decide`**, and **zero warnings**. Five ported `OQP15/GB/` files retain their upstream `linter.unusedSectionVars false` option (`THIRD_PARTY_LICENSES.md`).
- **Comparator surface:** `Challenge.lean` intentionally holds 14 `sorry` stubs as the Palomar audit contract (`comparator.json`); `Solution.lean` does not import `Challenge.lean`.
- **Outside-kernel verifiers:** `deliverable/verify_matrix_cert.py` (82 mutations rejected) and `deliverable/true_sinkhorn_check.py` (6 mutations rejected) use only the Python standard library and add zero axioms to Lean.
- **Process-isolation reserve:** Local Colab comparator runs used `--inadvisably-no-sandbox` due to missing `bwrap`; full sandboxed `con-ron` + `nanoda` + `bwrap` verification is executed by Palomar Registry CI upon submission.
- **Explicit non-claims / out-of-scope:** The general Open Quantum Problem 15 conjecture (`IsAbsolutelyPPT ↔ IsAbsolutelySeparable` for arbitrary spectra and dimensions `N, M ≥ 3`) remains **open**. Theorem 3 does not assert existence of entangled APPT states; Theorem 14 does not treat iterative Sinkhorn convergence.
