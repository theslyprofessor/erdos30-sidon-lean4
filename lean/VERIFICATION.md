# Lean 4 + Mathlib Verification Note (Paper 78: Erdos Problem #30)

## Toolchain and Dependencies

- **Lean toolchain:** `leanprover/lean4:v4.36.0` (see `lean/lean-toolchain`)
- **Mathlib revision:** `v4.36.0` (`leanprover-community/mathlib4`)
- **Lean options:** `autoImplicit = false`, `relaxedAutoImplicit = false`

## Files

- `Erdos30SidonExact.lean` (2,473 lines): Depends only on Mathlib (`Finset`, `Pow.Real`, `ExpDeriv`, `ExponentialBounds`, `IntervalIntegral`, `Bochner.Set`, `Prod`, `SpecificLimits`). Proves the Volterra covering identity, exact autocorrelation of the linear window, conserved quadratic tail identity, and explicit $E(M)$ energy bounds.
- `EndToEndClosures_P78_P102.lean` (2,474 lines): Part 1 (lines 1 to 1,949) imports `Paper59.Erdos30SidonExact` and proves:
  - `Paper59.isGammaGolomb_one_of_isSidonSet`
  - `Paper59.master_continuous_renewal_ineq`
  - `Paper59.paper78_gamma_golomb_cardinality_end_to_end` (Theorem B, general $\gamma \ge 1$)
  - `Paper59.paper78_erdos30_sidon_end_to_end` (Theorem B, Sidon sets $\gamma = 1$)
  - `Paper59.paper78_gamma_golomb_diameter_end_to_end` (Theorem A, general $\gamma \ge 1$)
  - `Paper59.paper78_erdos30_sidon_diameter_end_to_end` (Theorem A, Sidon sets $\gamma = 1$)

Note: `EndToEndClosures_P78_P102.lean` is copied verbatim from the parent `paper59` Lean 4 verification workspace (`Paper59/EndToEndClosures_P78_P102.lean`), so line 2 also imports `Paper59.Paper102Erdos33And158` for Part 2 (lines 1,951 to 2,474, Erdos Problem #33).

## Reproducing the Lean Kernel Check

### Option A: Inside a Lake Project with Mathlib v4.36.0 (Paper 78 Standalone)

Create a Lake project with `lean-toolchain` set to `leanprover/lean4:v4.36.0` and `lakefile.toml`:

```toml
name = "paper59"
version = "0.1.0"
defaultTargets = ["Paper59"]

[leanOptions]
pp.unicode.fun = true
autoImplicit = false
relaxedAutoImplicit = false

[[require]]
name = "mathlib"
scope = "leanprover-community"
rev = "v4.36.0"

[[lean_lib]]
name = "Paper59"
```

Place `Erdos30SidonExact.lean` under `Paper59/Erdos30SidonExact.lean`. To check Part 1 (Paper 78) standalone without `Paper102Erdos33And158.lean`, remove line 2 (`import Paper59.Paper102Erdos33And158`) and Part 2 (from line 1,951 onward) in a working copy `Paper59/EndToEndClosures_P78.lean`, then run:

```bash
lake exe cache get
lake build Paper59.Erdos30SidonExact Paper59.EndToEndClosures_P78
```

### Option B: Inside the Full `paper59` Verification Bundle

With `Paper59/Erdos30SidonExact.lean`, `Paper59/Paper102Erdos33And158.lean`, and `Paper59/EndToEndClosures_P78_P102.lean` in place:

```bash
lake build Paper59.Erdos30SidonExact Paper59.EndToEndClosures_P78_P102
```

## Axiom Audit

Static audit of both `Erdos30SidonExact.lean` and `EndToEndClosures_P78_P102.lean`:
- `sorry`: 0
- `admit`: 0
- custom `axiom`: 0
- `native_decide`: 0

All exported theorems depend only on standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`).
