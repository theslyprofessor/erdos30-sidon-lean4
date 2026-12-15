# Exact Continuous Renewal Bounds for Sidon Sets and gamma-Golomb Rulers (Erdos Problem #30)

Release package for Paper 78:
**Exact Continuous Renewal Bounds for Sidon Sets and gamma-Golomb Rulers: Sharp All-N Constants, Uniform Distribution, and Resolution of Two Conjectures of Carter-O'Bryant-Tao**

- **Author:** Nakul Tiruviluamala (UC San Diego / Southwestern College)
- **Date:** December 12, 2026
- **Portal:** https://math.tiruviluamala.com/?view=papers

## Abstract

Let $h(N)$ denote the maximum cardinality of a Sidon set in $\{1, \dots, N\}$, and more generally consider finite $\gamma$-Golomb rulers $\mathcal{A} \subset \mathbb{Z}$, where every nonzero integer has at most $\gamma$ ordered representations as $a - b$ with $a, b \in \mathcal{A}$. We introduce an untruncated continuous renewal-kernel method built from the one-sided linear window $W(y) = \frac{2}{H}(1 - y/H)\mathbf{1}_{[0,H]}(y)$ and the continuous renewal density $r$ of the uniform distribution $U(0, 1)$, with zero discretization, zero computer optimization, zero Laplace transforms, and no threshold $N \ge N_0$.

This yields five sharp results:
1. Universal all-$k$ diameter bound $\mathrm{diam}(\mathcal{A}) > \frac{1}{\gamma}\left(k^2 - \frac{4\sqrt{2}}{3} k^{3/2}\right)$ for every $\gamma \ge 1$ and $k \ge 1$, without optimal Golomb ruler tables.
2. Universal all-$N$ cardinality bound $|\mathcal{A}| < \sqrt{\gamma N} + \frac{2\sqrt{2}}{3}(\gamma N)^{1/4} + \frac{4}{9}$ for every $\gamma \ge 1$ and $N \ge 1$, attaining both the optimal second-order coefficient $\frac{2\sqrt{2}}{3}$ and constant term $\frac{4}{9}$.
3. Sharp uniform distribution constant $8/3$ for dense $\gamma$-Golomb rulers, improving $2.668$.
4. Sharp universal lower bound $2\sqrt{\alpha\beta} \ge \frac{4\sqrt{2}}{3}$ for all WT-triples (strong or signed with $\mathbb{E}[w \ast \tilde{w}] \ge 0$, random or deterministic, single-scale or multi-scale), resolving Carter-O'Bryant-Tao Conjectures 5.2 and 5.3.
5. Disproof of both halves of Carter-O'Bryant-Tao Conjecture 7.1 ($x_1 = x_2 = x_3 = \frac{4\sqrt{2}}{3}$) and affirmative resolution of Akwei Open Question (i) ($\gamma^*_{\mathrm{sym}} = \frac{2\sqrt{2}}{3}$) via an exact deterministic renewal witness and the symmetric boxcar mixture identity $R_{\mathrm{lin}}(s) = \int_0^1 4\theta^3 (f_\theta \ast \tilde{f}_\theta)(s)\,d\theta$.

## Theorem Table

| Result | Statement | Exact Rational Certificate | Lean 4 + Mathlib Declaration |
| --- | --- | --- | --- |
| Theorem A | $\mathrm{diam}(\mathcal{A}) > \frac{1}{\gamma}\left(k^2 - \frac{4\sqrt{2}}{3} k^{3/2}\right)$ for all $\gamma \ge 1$, $k \ge 1$ | `anc/certify_paper78.py` (`[THEOREM 1 / A]`) | `Paper59.paper78_gamma_golomb_diameter_end_to_end`, `Paper59.paper78_erdos30_sidon_diameter_end_to_end` |
| Theorem B | $|\mathcal{A}| < \sqrt{\gamma N} + \frac{2\sqrt{2}}{3}(\gamma N)^{1/4} + \frac{4}{9}$ for all $\gamma \ge 1$, $N \ge 1$ | `anc/certify_paper78.py` (`[THEOREM 2 / B]`) | `Paper59.paper78_gamma_golomb_cardinality_end_to_end`, `Paper59.paper78_erdos30_sidon_end_to_end` |
| Theorem C | Uniform distribution constant improved from $2.668$ to $8/3$ | Analytic (from exact renewal table energy) | Analytic in `paper/main.tex` |
| Theorem D | Universal WT-triple barrier $2\sqrt{\alpha\beta} \ge \frac{4\sqrt{2}}{3}$ (signed and multi-scale) | `anc/certify_paper78.py` (`[THEOREM 4 / D]`) | Analytic + exact rational certificate |
| Theorem E | $x_1 = x_2 = x_3 = \frac{4\sqrt{2}}{3}$ and $\gamma^*_{\mathrm{sym}} = \frac{2\sqrt{2}}{3}$ | `anc/certify_paper78.py` (`[THEOREM 5 / E]`) | Analytic + exact rational certificate |
| Master Inequality | $k^2 \le \left(\gamma + \frac{4(k-\gamma)}{3H}\right)\left(N + \left(\frac{2}{3} + E(1 + N/H)\right)H\right)$ | `anc/certify_paper78.py` | `Paper59.master_continuous_renewal_ineq` |
| Kernel Identities | Volterra covering, exact autocorrelation, quadratic conservation, $E(M)$ bounds | `anc/certify_paper78.py` | `Paper59.Erdos30.*` in `lean/Erdos30SidonExact.lean` |

## Repository Layout

- `paper/main.pdf`: Compiled manuscript PDF (SHA-256 `ca0549f7651dc25a332cd04fbb36f8b6cfe10cee00bfc1e4116da1de12435cb3`).
- `paper/main.tex`: LaTeX source (SHA-256 `3fff262c2ac81bd2b0e424dd3c434938ce2dd3dbfd2e3a400569c570977d2f44`).
- `anc/certify_paper78.py`: Standalone Python 3 standard-library zero-float exact rational interval verifier (SHA-256 `e084bff41d4502f0e24f850a14d350adc22183616a68716175bbe81f8df24bc3`).
- `lean/EndToEndClosures_P78_P102.lean`: Complete end-to-end textbook Lean 4 + Mathlib closure for Paper 78 Theorems A and B (along with Paper 102 in the shared module; zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`).
- `lean/Erdos30SidonExact.lean`: Exact renewal/Volterra kernel and $E(M)$ energy module imported by `EndToEndClosures_P78_P102.lean` (zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`).
- `lean/lean-toolchain`: Pinned Lean toolchain (`leanprover/lean4:v4.36.0`).
- `lean/VERIFICATION.md`: Step-by-step instructions for reproducing the Lean 4 + Mathlib check.

## Verification

### 1. Zero-Float Exact Rational Certificate (Python 3 stdlib only)

Requires only Python 3 (no external packages):

```bash
python3 anc/certify_paper78.py
```

Expected final summary line:

```text
=== PAPER 78 ZERO-FLOAT EXACT RATIONAL CERTIFICATION: ALL PASS ===
```

### 2. Lean 4 + Mathlib Formalization

The Lean 4 formalization targets `leanprover/lean4:v4.36.0` with Mathlib `v4.36.0` (`autoImplicit = false`, `relaxedAutoImplicit = false`) and proves the textbook predicates `IsSidonSet` and `IsGammaGolomb` through Theorems A and B (`paper78_erdos30_sidon_diameter_end_to_end`, `paper78_gamma_golomb_diameter_end_to_end`, `paper78_erdos30_sidon_end_to_end`, `paper78_gamma_golomb_cardinality_end_to_end`) using standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`.

See [lean/VERIFICATION.md](lean/VERIFICATION.md) for the exact `lakefile.toml` configuration and `lake build` commands.
