# Matrix-Level Results on Open Quantum Problem 15 (Separability from Spectrum) in Lean 4

Machine-checked Lean 4 (`v4.36.0`, Mathlib `fc4f59e5`, **362 `module` files · 96,897 lines**) formalization certifying **14 flagship matrix-level theorems** on **Open Quantum Problem 15** (*separability from spectrum* / absolute separability vs. absolute PPT), built directly on the six verbatim definitions `IsDensityMatrix`, `partialTranspose`, `IsPPT`, `IsSeparable`, `IsAbsolutelySeparable`, and `IsAbsolutelyPPT` from `google-deepmind/formal-conjectures` (`FormalConjectures/OpenQuantumProblems/15.lean`).

Among the 14 unconditionally kernel-verified comparator results (zero `native_decide`, zero `sorry` outside `Challenge.lean`, zero warnings in all 361 proof modules, strictly standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **Strict Strengthening Beyond Gurvits–Barnum (2002) / `PALOMAR-2026-12-08-000017` (`purity_beyond_gurvits_barnum`):** for every fixed $N, M \ge 2$, there exists $\eta > 0$ such that every absolutely PPT density matrix $\rho$ on $\mathbb{C}^N \otimes \mathbb{C}^M$ with $\operatorname{Tr}(\rho^2) \le \frac{1}{NM-1} + \eta$ is absolutely separable.
2. **Singular Partial Transpose Separability & Uniform Interior Gap (`singular_pt_separable`, `appt_entangled_interior_gap`):** for every $N, M \ge 2$, every absolutely PPT state with $\det(\rho^\Gamma) = 0$ is separable, and there exists $\varepsilon > 0$ such that every entangled APPT state satisfies $\lambda_{\min}(\rho) \ge \varepsilon$ and $\lambda_{\min}(\rho^\Gamma) \ge \varepsilon$.
3. **Strict Extension Beyond Kondra et al. (May 2026) (`spectral_ratio_beyond_kondra`):** for every $2 \le N \le M$, there exists $\eta' > 0$ such that every invertible ordinary PPT state with spectral ratio $\lambda_{\max}(\rho)/\lambda_{\min}(\rho) \le \frac{N+1}{N-1} + \eta'$ is separable (including multi-dimensional partial-transpose kernels).
4. **Exact Sharp Rank-2 Two-Qutrit Threshold $x = \sqrt{2}$, Equality Uniqueness & Open Spectral Neighborhood (`bp_two_smallest_eig_sum_3x3`, `rank_two_two_level_as_3x3`, `rank_two_two_level_not_appt_gt_sqrt2`, `canonical_plane_unique_supporting_witness`, `rank_two_critical_spectral_nbhd_as`):**
   - For every rank-2 orthogonal projector $P$ on $\mathbb{C}^3 \otimes \mathbb{C}^3$, the two-level state $\frac{I + xP}{9 + 2x}$ is **absolutely separable** for the **entire** APPT interval $0 \le x \le \sqrt{2}$ — and fails `IsAbsolutelyPPT` for every $x > \sqrt{2}$ (sharp).
   - Equivalently, every unit-trace product-positive witness $W$ on $\mathbb{C}^3 \otimes \mathbb{C}^3$ satisfies $\langle v_1|W|v_1\rangle + \langle v_2|W|v_2\rangle \ge -1/\sqrt{2}$ for every orthonormal pair $v_1, v_2$.
   - On the canonical equality plane $\operatorname{span}\{(|01\rangle+|10\rangle)/\sqrt{2}, (|02\rangle+|20\rangle)/\sqrt{2}\}$, the supporting tangent witness $(P_\psi)^\Gamma$ with $\psi = \tfrac{1}{\sqrt{2}}|00\rangle - \tfrac{1}{2}(|11\rangle+|22\rangle)$ is **unique**.
   - There exists $\delta > 0$ such that every APPT density matrix on $\mathbb{C}^3 \otimes \mathbb{C}^3$ within Euclidean spectral distance $< \delta$ of $(I + \sqrt{2}P_{\mathrm{can}})/(9 + 2\sqrt{2})$ is absolutely separable.
   - Certified **inside the pure Lean 4.36.0 kernel** via a self-contained proof of Horodecki $2 \times 3$ PPT sufficiency, an $S^2 \to \mathbb{C}$ odd-map zero theorem, and a **48-sector parallel fan-out exact integer certificate** (`19,455` spatial leaves, `119,905` metric filter applications, `149,633` quadratic tests — zero `native_decide`).
5. **Uniform Exclusion of a Thickened Contact Witness Triangle (`contact_triangle_no_bp_witness_3x3`):** no unit-trace Hermitian matrix on $\mathbb{C}^3 \otimes \mathbb{C}^3$ whose spectrum lies within $\ell_\infty$-distance $10^{-5}$ of $\operatorname{conv}\{w^{(5)}, v^{(7)}, v^{(8)}\}$ can be product-positive in **any** eigenbasis (dense or sparse), proved via a 12-point exact complex Gaussian quadrature and 105 positive degree-5 Bernstein coefficients.
6. **Universal Linear & Superlinear Witness Defect-Rank Exclusions (`appt_witness_nonneg_of_defect_rank_le_max`, `appt_witness_nonneg_superlinear`):** no product-positive witness $W = cI - K$ ($K \succeq 0$) detects any APPT state on $\mathbb{C}^N \otimes \mathbb{C}^M$ whenever either (a) $3 \le N \le M$ and $\operatorname{rank}(K) \le M$, or (b) $4 \le p \le N \le M$ and $\operatorname{rank}(K) \le r$ satisfy the head/tail size bounds $p(p-1)/2 \le r$ and $p(p+1)/2 \le NM - r$, the linear cap $2r \le (N-1)M$, and the harmonic budget $r \cdot B_p(r) \le M^2$ with $B_p(r) = 4 + \sum_{j=5}^{p-1}\frac{4}{j} + \frac{4(r - p(p-1)/2)}{(p-1)^2}$. In the balanced/proportional dimension regime $N \le M = O(N)$ (e.g., square systems $N = M$, taking $p = \lfloor\sqrt{2r}\rfloor \le N$), all hypotheses hold simultaneously up to $r = \Omega(M^2/\log N)$ (certifying e.g. $r = 13$ in $8\times 8$, $18$ in $10\times 10$, $53$ in $20\times 20$, and $787$ in $100\times 100$); for fixed $N$ as $M \to \infty$, the condition $2r \le (N-1)M$ caps the certified rank linearly at $\lfloor(N-1)M/2\rfloor$.
7. **Frobenius Witness Bound (`bp_frobenius_sq_le_trace_sq`):** $\operatorname{Tr}(W^2) \le (\operatorname{Tr} W)^2$ for every product-positive $W$ (ported from `OQP15/GB/`).
8. **Balanced Sinkhorn Local Filtering Breaks APPT (`sinkhorn_balanced_breaks_appt_3x3`):** explicit exact-rational counterexample in $\mathbb{C}^3 \otimes \mathbb{C}^3$ (`OQP15/TrueSinkhorn.lean`) proving that an invertible diagonal local filter $A \otimes B$ ($A = \operatorname{diag}(4,5,4)$, $B = \operatorname{diag}(3,3,4)$) can map an **absolutely separable** Gurvits–Barnum state $\rho$ ($\operatorname{Tr}(\rho^2) = 87{,}484{,}517 / 701{,}879{,}049 < 1/8$) to a separable state $\sigma = \operatorname{diag}(Z)/90$ with **exact maximally mixed marginals** $\operatorname{Tr}_B(\sigma) = \operatorname{Tr}_A(\sigma) = \frac{1}{3} I_3$ that fails `IsAbsolutelyPPT` (witnessed by a rational orthogonal $3\text{--}4\text{--}5$ rotation $U \in O(9,\mathbb{Q})$ and integer test vector $v = 4|0,1\rangle - |1,0\rangle$ giving $v^*(U\sigma U^*)^\Gamma v = -28/375 < 0$).

> **Honest Scope & Limitations:**
> - The **general** Open Quantum Problem 15 (`IsAbsolutelyPPT ρ ↔ IsAbsolutelySeparable ρ` for arbitrary ranks and arbitrary dimensions $N, M \ge 3$) **remains open**; this repository makes no claim of resolving the full conjecture.
> - **Theorem 3 (`appt_entangled_interior_gap`)** proves that any entangled APPT state stays uniformly strictly inside the state and PPT cones without asserting that entangled APPT states exist.
> - **Theorem 5 (`bp_frobenius_sq_le_trace_sq`)** and the closed Gurvits–Barnum baseline (`OQP15/GB/`) are ported to Lean 4.36.0 `module` format from **Wentao Li** (`PALOMAR-2026-12-08-000017` / `VictorLiwentao/fc-palomar-proofs`, Apache-2.0) and **Antony Lewis** (`cmbant/ppt-gme-three-qubit`, MIT); original license notices are preserved verbatim (see [`THIRD_PARTY_LICENSES.md`](THIRD_PARTY_LICENSES.md)). Five ported `OQP15/GB/` files retain their upstream `set_option linter.unusedSectionVars false` setting.
> - **Theorem 14 (`sinkhorn_balanced_breaks_appt_3x3`)** formally certifies in Lean both marginal-balancing equations $\operatorname{Tr}_B(\sigma) = \frac{1}{3}I_3$ and $\operatorname{Tr}_A(\sigma) = \frac{1}{3}I_3$ together with `IsAbsolutelySeparable ρ`, `IsSeparable σ`, and `¬ IsAbsolutelyPPT σ` (replacing an earlier un-balanced auxiliary filter example); it does not treat iterative Sinkhorn convergence or resolve general OQP 15.
> - **No claim of informal mathematical priority** is made beyond transparent comparison with the cited literature (Gurvits–Barnum 2002, Hildebrand 2007, Horodecki 1996, Kraus–Cirac–Karnas–Lewenstein 2000, Johnston 2013, Arunachalam–Johnston–Russo 2015, Song–Chen 2025, Kondra et al. 2026, Tran 2026).

## Certified Declarations (`14/14` Flagship Comparator Targets)

All 14 declarations in [`Challenge.lean`](Challenge.lean) / [`comparator.json`](comparator.json) are proved across [`OQP15/`](OQP15/) (re-exported by [`OQP15.lean`](OQP15.lean) and [`Solution.lean`](Solution.lean)) with **0 `sorry`** in all 361 proof modules, **0 proof warnings**, **0 `native_decide`**, **362/362 `module` P1 compliance**, and exclusively `[propext, Classical.choice, Quot.sound]`:

| # | Declaration (`OpenQuantumProblem15.*`) | Summary |
|---:|---|---|
| 1 | **`purity_beyond_gurvits_barnum`** | $\forall N, M \ge 2, \exists \eta > 0$: APPT and $\operatorname{Tr}(\rho^2) \le \frac{1}{NM-1} + \eta \implies$ AS |
| 2 | **`singular_pt_separable`** | $\forall N, M \ge 2$: APPT and $\det(\rho^\Gamma) = 0 \implies$ Separable |
| 3 | **`appt_entangled_interior_gap`** | $\forall N, M \ge 2, \exists \varepsilon > 0$: entangled APPT $\implies \lambda_{\min}(\rho), \lambda_{\min}(\rho^\Gamma) \ge \varepsilon$ |
| 4 | **`spectral_ratio_beyond_kondra`** | $\forall 2 \le N \le M, \exists \eta' > 0$: invertible PPT with $\lambda_{\max}/\lambda_{\min} \le \frac{N+1}{N-1} + \eta' \implies$ Separable |
| 5 | **`bp_frobenius_sq_le_trace_sq`** | `IsProductPositive W` $\implies \operatorname{Tr}(W^2) \le (\operatorname{Tr} W)^2$ (via ported `OQP15/GB/`) |
| 6 | **`bp_two_smallest_eig_sum_3x3`** | Unit-trace `IsProductPositive W` on $\mathbb{C}^3 \otimes \mathbb{C}^3 \implies \langle v_1|W|v_1\rangle + \langle v_2|W|v_2\rangle \ge -1/\sqrt{2}$ |
| 7 | **`rank_two_two_level_as_3x3`** | Every rank-2 orthogonal projector $P$ on $\mathbb{C}^3 \otimes \mathbb{C}^3$, $0 \le x \le \sqrt{2} \implies \frac{I+xP}{9+2x}$ is AS |
| 8 | **`rank_two_two_level_not_appt_gt_sqrt2`** | $\forall x > \sqrt{2}, \exists$ rank-2 projector $P$ on $\mathbb{C}^3 \otimes \mathbb{C}^3$: $\frac{I+xP}{9+2x}$ fails APPT |
| 9 | **`canonical_plane_unique_supporting_witness`** | Unique unit-trace product-positive supporting witness $(P_\psi)^\Gamma$ on the canonical rank-2 plane |
| 10 | **`rank_two_critical_spectral_nbhd_as`** | $\exists \delta > 0$: APPT within spectral Frobenius distance $< \delta$ of $(I+\sqrt{2}P_{\mathrm{can}})/(9+2\sqrt{2}) \implies$ AS |
| 11 | **`contact_triangle_no_bp_witness_3x3`** | No unit-trace Hermitian matrix ($\sum_i w_i = 1$) with spectrum within $10^{-5}$ ($\ell_\infty$) of $\operatorname{conv}\{w^{(5)}, v^{(7)}, v^{(8)}\}$ is product-positive in any eigenbasis |
| 12 | **`appt_witness_nonneg_of_defect_rank_le_max`** | $\forall 3 \le N \le M$: `IsProductPositive (cI - K)` with $K \succeq 0$, $\operatorname{rank}(K) \le M \implies \operatorname{Re}\operatorname{Tr}(W\rho) \ge 0$ |
| 13 | **`appt_witness_nonneg_superlinear`** | For $4 \le p \le N \le M$, $\frac{p(p-1)}{2} \le r$, $\frac{p(p+1)}{2} \le NM - r$, $2r \le (N-1)M$, and $r \cdot B_p(r) \le M^2$ ($\Omega(M^2/\log N)$ in the proportional regime $N \le M = O(N)$, e.g. $r \le 787$ in $100 \times 100$; capped at $\lfloor(N-1)M/2\rfloor$ for fixed $N$), $\operatorname{rank}(K) \le r \implies \operatorname{Re}\operatorname{Tr}(W\rho) \ge 0$ on APPT |
| 14 | **`sinkhorn_balanced_breaks_appt_3x3`** | Invertible local diagonal balancing $A \otimes B$ maps an AS Gurvits–Barnum state ($\operatorname{Tr}\rho^2 < 1/8$) to separable $\sigma$ with $\operatorname{Tr}_A\sigma = \operatorname{Tr}_B\sigma = \frac{1}{3}I_3$ and $\neg\mathrm{APPT}(\sigma)$ |

## Reproducibility & Independent Verification

```bash
# Build all 362 Lean 4.36.0 modules and run the Palomar comparator (~11.5 min cold rebuild)
lake exe cache get && lake build
lake comparator --config comparator.json

# Run standalone zero-dependency Python verifiers (82 + 6 adversarial mutations rejected, outside Lean)
python3 -I -B deliverable/verify_matrix_cert.py
python3 -I -B deliverable/true_sinkhorn_check.py
```

- **Trusted Computing Base:** See [`TRUST.md`](TRUST.md).
- **Double independent adversarial review:** every phase (Phases 1, 2, 3, and Theorem 14 balanced Sinkhorn) underwent independent read-only dual-agent mathematical and formal review verifying all 14 compared signatures, 6 verbatim definitions, 15 shared O9 definitions, 362 P1 modules, and all `82 + 6` adversarial mutation rejections in [`deliverable/verify_matrix_cert.py`](deliverable/verify_matrix_cert.py) and [`deliverable/true_sinkhorn_check.py`](deliverable/true_sinkhorn_check.py).

## Accompanying Note & License

- Accompanying mathematical note: [`paper/PAPER_NOTE.pdf`](paper/PAPER_NOTE.pdf) ([LaTeX source](paper/PAPER_NOTE.tex)); initial preprint archived as [`hexagon:2612.02322v1`](https://hexagonmath.org/2612.02322v1) (revised to certify the balanced-marginal Sinkhorn Theorem 14 in Lean).
- Author & Maintainer: **Romain Kocupyr** (`RoaminS`)
- License: **Apache-2.0** (see [`LICENSE`](LICENSE) and [`THIRD_PARTY_LICENSES.md`](THIRD_PARTY_LICENSES.md))
