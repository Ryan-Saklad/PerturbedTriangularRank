# Vendor/AxiomMatrixTools

This directory contains a minimal vendored subset of [`AxiomMath/erh-totally-real`](https://github.com/AxiomMath/erh-totally-real) pinned at commit `c578e9b1b80b7d649bde82eb8f0ff02d176ae301`.

## Licence and Attribution

- **Licence:** `Apache-2.0` (full text reproduced in [`LICENSE`](LICENSE)).
- **Upstream notices:** [`NOTICE`](NOTICE), [`ATTRIBUTION.md`](ATTRIBUTION.md).
- Copyright remains with the upstream authors and copyright holders named in the source files and notices.

## Local Modifications

Compared with the pinned upstream commit, the files included here carry only packaging and toolchain-compatibility adjustments (mathematical statements are unchanged):

1. Internal imports and namespaces are remapped under `Vendor.AxiomMatrixTools.*`.
2. Lean 4 module headers (`module`, `public import`, `@[expose] public section`) are added for compatibility with the Lean 4.37.1 module system.
3. Minimal elaboration adjustments are applied where required for Lean 4.37.1 / Mathlib compatibility.

## Included Modules

- `MinorProducts.lean`
- `OstrowskiTaussky.lean`
- `PosSemidefDet.lean`
