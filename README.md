# Yang–Mills mass gap — Lean research development

This repository records a formal mathematical research program toward the Yang–Mills existence and mass-gap problem. It is **not a proof of the Millennium Prize problem**. The current Lean source verifies concrete results for a finite periodic SU(2) Wilson lattice together with conditional results and explicitly identified open obligations.

## Verified in the current Lean file

- Actual normalized finite periodic SU(2) Wilson probability measure for nonnegative coupling, constructed using normalized Haar measure and the Wilson action; gauge invariance.
- Finite site-plane reflection positivity and site/link reflection invariance. Full link-plane reflection positivity as a statement about the measure remains open.
- Exact time-slice action factorization, a strictly positive pointwise, symmetric and gauge-invariant transfer kernel, and its bounded self-adjoint integral operator on complex L².
- Joint continuity of the actual finite transfer kernel and compactness of the actual transfer operator at fixed finite lattice regulator and nonnegative coupling.
- Positive-semidefiniteness of the actual one-step transfer operator (`transferOperator_isPositive`).
- A normalized, strictly positive, gauge-invariant vacuum, unique up to scalars, with a strict gap at each fixed finite regulator (`finiteSU2C04_verified`). The gap constant contains `transferFloor`, which decays exponentially in coupling times spatial volume, so it is not a uniform gap.
- Finite-source conditional-expectation and L² projection/Pythagorean identities. These do not establish the needed physical source-relative attenuation inequality.

## Open mathematical obligations

The original-time stationary Wilson law and the quantitative source-relative attenuation and uniform cutoff-energy estimates (C12/C13) remain unresolved. The fixed-regulator results do not prove a regulator-uniform positive mass gap, continuum construction and reconstruction, or the general theorem for all compact simple gauge groups. Historical inactive archive blocks and conditional interfaces should not be read as established physical results.

## Reproduction and verification

- Lean: **4.37.0-rc2**, commit `97c12b4b3a30da846df0acb6ea9bedffa21428ea`
- Mathlib: commit `0c200c9b54fe785fbaeea52be8f47c60245788bc`
- `YangMills.lean` SHA-256: `c13fc8e6dcbd7f649577a23d606820436214bd4206cde622319a76ef8336a710`

Use a Mathlib project at the specified revision, with its matching Lean toolchain and all stock imports compiled (including the bounded-continuous-function Arzelà–Ascoli module), then run from that project:

```sh
lake env lean /absolute/path/to/YangMills.lean
```

The exact distributed source passed full native compilation with exit code 0, no Lean errors or warnings, and no admitted proofs in the audited development. Its terminal archive audit reported 1077 theorem identities, with 76 separate explicit finite-source theorem checks; these are audit counts, not counts of newly proved mathematical results. Audited theorem dependencies use only Lean's standard axioms (propositional extensionality, classical choice and quotient soundness).

## Problem statement

[Clay Mathematics Institute — Yang–Mills existence and mass gap (official problem description)](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf)
