# Absence of superconducting off-diagonal long-range order in extended half-filled Hubbard models

**Zero-temperature theorems and Lean 4 formalization** · 29 December 2026

This repository presents two related analytical works and their machine-checked main statements. The common model is a connected, bipartite lattice graph permitting arbitrary complex orbital hopping phases and spatially extended repulsive density interactions. No numerical calculation is needed for the theorems.

## The model

For a finite connected bipartite graph \(\Lambda\) with \(V\) vertices, consider the centered spin-independent Hamiltonian

\[
H=\sum_{ij,\sigma}K_{ij}c^\dagger_{i\sigma}c_{j\sigma}
+\frac12\sum_{ij}W_{ij}(n_i-1)(n_j-1).
\]

We assume a sequence of graphs with uniformly bounded degree and volume tending to infinity; Hermitian hopping supported on opposite-sublattice edges, with uniform positive lower and finite upper bounds on its edge magnitudes but arbitrary complex phases; real symmetric density matrix \(W\) of fixed finite graph range, uniformly bounded absolute row sums, and \(W\succeq w_{\min}I\) for a fixed \(w_{\min}>0\). The state is any ground state of the full half-filled total-particle-number sector \(N=V\), without fixing magnetization. These conditions include the ordinary repulsive nearest-neighbor Hubbard model and selected extended-interaction and magnetic-flux variants.

## Results

| Theorem | Scope | Main Lean declaration |
|---|---|---|
| Singlet pair ODLRO exclusion | All spin-singlet two-electron pair modes, with **no restriction** on the internal distance | `Hubbard.GraphPair.Singlet.eigenvalue_limit` |
| Pure local even-charge condensate exclusion | Any fixed positive integer \(p\) and fixed graph radius \(r\); spin-scalar pure \(2p\)-electron annihilation families, including charge-4e and higher even charge | `Hubbard.GraphPair.Reflect.Extended.pure_sup_limit` |
| Dressed local even-charge scalar exclusion | Any fixed nonzero integer charge parameter and fixed graph radius; local spin-scalar operators, including neutral density/spin dressing | `Hubbard.GraphPair.Reflect.Extended.Triplet.dressed_sup_limit` |
| Local triplet pair ODLRO exclusion | All triplet components with fixed maximum internal graph distance, including equal-spin and nonunitary combinations | `Hubbard.GraphPair.Reflect.Extended.Triplet.triplet_gram_limit`, `local_triplet_unit_gram_limit` |

The mathematical content is a subextensive maximum pair/charged-operator Gram occupation: its largest eigenvalue, or the corresponding supremum for normalized collective local modes, divided by \(V\), tends to zero. This is Yang-type ODLRO exclusion in the stated operator families. It is **not** an exclusion of arbitrary unrestricted nonlocal triplet or higher-order RDMs, not a charge-gap theorem, not a theorem about doped/same-sublattice-hopping models, and not a finite-temperature BKT or stiffness result.

## Analytical proofs and relation to Lean

- [Singlet pair and local composite condensates](proofs/singlet-and-composite.md).
- [Dressed local scalars and fixed-internal-range triplet condensates](proofs/dressed-and-triplet.md).
- [Formal statements and axiom audit](evidence/).

The Lean proof may follow a different equivalent route from the analytical exposition; in particular, the triplet development includes a direct four-electron witness construction. The formal declarations, with all assumptions, are the precise machine-checked statements. Both mathematical proof notes and formal code are provided to make independent checking possible.

## Reproducibility

Install Lean via elan (version pinned in `lean-toolchain`, Lean 4.37.1) and Python 3.10+. The Mathlib version and transitive dependencies are pinned in `lake-manifest.json`.

```bash
lake exe cache get
python3 verify.py
```

The verification script builds the public `NoGo` entry, queries all 29 zero-temperature target declarations and their axioms, then replays all local compiled modules with `leanchecker`. The zero-temperature import closure contains 69 source modules plus the root entry; the finite-temperature working drafts and conditional declarations are intentionally excluded. The [evidence](evidence/) includes the original independent zero-temperature build reports from the pinned source; an additional independent combined-closure replay is in progress, and its results will be linked here.

## Attribution and prior work

This work extends Benedikt Fauseweh, *Lean Proof for Absence of Superconductivity in the Half-Filled Hubbard Model* (2026), [arXiv:2612.34872](https://arxiv.org/abs/2612.34872), whose original formal source is [Zenodo 25394137](https://doi.org/10.5281/zenodo.25394137), licensed CC BY 4.0. We retain the source attribution, licence and adaptation descriptions in [PROVENANCE.md](PROVENANCE.md). The original real-hopping onsite-repulsion result is prior; the extended interaction, complex hopping, higher fixed-local-charge and local triplet results are the scope of this release. No claim of exhaustive literature priority is made.

Maintained by Xiangyu Ma (@sylas12138). The proofs and formalization were developed with AI-assisted mathematical research and independent review.

