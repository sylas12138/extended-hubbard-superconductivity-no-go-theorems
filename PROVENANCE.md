# Sources, attribution and versions

The upstream proof is Benedikt Fauseweh, *Lean Proof for Absence of superconductivity in the half-filled Hubbard model* (2026), [Zenodo 25394137](https://doi.org/10.5281/zenodo.25394137), file `FullDensity.lean`, MD5 `78820e5138f79917ab397beb1f91dd41`. It is used and modified under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). No endorsement is implied. The companion paper is [arXiv 2612.34872v1](https://arxiv.org/abs/2612.34872v1).

Local modifications by manybody-lab on 2026-12-29 include the Lean/mathlib 4.37.1 port, module boundaries, public access to intermediate lemmas, new weighted complex hopping and real charge interactions, and adaptations of the indicated proof arguments. The original upstream result concerns real unit hopping and on-site repulsion. Recompiling it alone does not establish the extensions.

| Adapted source | Original lines |
| --- | --- |
| NoGo/Original/Fock.lean | 1–1417 |
| NoGo/Original/Energy.lean | 1418–2628 |
| NoGo/Original/Polar.lean | 2629–4022 |
| NoGo/Original/Window.lean | 4023–5810 |
| NoGo/Original/Cost.lean | 5811–6772 |
| NoGo/Original/Spin.lean | 6773–7831 |
| NoGo/Upstream.lean | 7832–8849 |

Additional proofs in this project use the same definitions and adapt portions of the upstream proofs where stated. Credit and licence above also apply to these adaptations.

The unrestricted-pair extension adds an exterior-mode argument, a remote measurement and a spectral estimate. The equal-time CAR, polar decomposition and conditioning steps build on the earlier development. In particular, the shifted square root in `TripletFilter.lean` adapts `measure_root`, and the Hermiticity conversion in `TripletSpectral.lean` follows `root_shift` in `Original/Window.lean`. Both source files identify the upstream work and the changes. The full spin-orbital conclusion uses the original definition of `largestFullEigenvalue`.

The following additional modules in `NoGo/` acknowledge the upstream proof or its arguments in their source comments. These references cover both adaptations and methodological credit.

`Boost.lean`, `Exclusion.lean`, `Gram.lean`, `Ground.lean`, `Local.lean`, `Moment.lean`, `PairCost.lean`, `PairExclude.lean`, `PairMoment.lean`, `PairTrial.lean`, `Reflection.lean`, `SpinComm.lean`, `Trial.lean`, `TripletFilter.lean`, `TripletMoment.lean`, `TripletSpectral.lean`, `Uniform.lean`.

For mixed files, the [license scope](LICENSE) distinguishes adapted material from original contributions. The source comments describe how the upstream work is used.

The development hashes below for analytical drafts and source imports identify internal snapshots. For the historical fixed-range release, compare the [Lean source revision](https://github.com/sylas12138/extended-hubbard-superconductivity-no-go-theorems/tree/eb9e7ffbf07a211e908697e1c58ceef1cd72bfeb) and the [replay record](https://github.com/sylas12138/extended-hubbard-superconductivity-no-go-theorems/blob/df191ef3e89b76340a99c6d75c140cd18d50b19f/evidence/replay-macos/README.md). These two public revisions have identical Lean sources. The unrestricted-pair [source snapshot](https://github.com/sylas12138/extended-hubbard-superconductivity-no-go-theorems/tree/f36d1ece59d2b572c52f3a75e1f48d2e1dc42d14) adds 47 modules and seven target queries. See the [new replay](evidence/replay-unrestricted/README.md) and [theorem map](proofs/unrestricted-pairs.md).

The extensions audited here are the original analytical singlet/composite snapshot `7b456e2e4c34d5f8e8f6eccfd2ab6d04480aee60` and the dressed-scalar/triplet snapshot `5c57ecad191877a2aa29f1badefa0f8c5db771d9`. The mathlib revision is `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Each source text was read at the specified commit, not a moving branch.

The first public release contained the exact zero-temperature source modules from the verified 2026-12-29 source snapshot `322cf73c6a3e3e0441fc20d8d8302fa9884700b0`. That initial root entry covered 29 zero-temperature targets. The expanded public release adds the square-torus finite-temperature charge stiffness theorem and its physical locality and Ward bridges. It contains 127 source files taken byte-for-byte from the pinned original snapshot, eight newly completed bridge modules, and the combined root (136 Lean files, 41 public target queries). That release did not include the weak-breaking/density extension. The final four-development release adds the now-complete actual weak-breaking and mean-density theorems. It contains 196 source modules under `NoGo/` plus the combined root (197 Lean files and 63 public targets): 145 of the original uploaded source files are byte-identical, `DensityMain.lean` is refined to use the even-size volume sequence, and 50 further modules are added for locality, exact physical Ward bridges, real Taylor jets, Gaussian filtered CAR, and the finite-volume density conversion. Thirteen formerly top-level proof modules are placed under `NoGo/`, with corresponding import path normalization; mathematical statements and proofs are unchanged by that relocation. The accompanying mathematical proof texts reproduce their analytical derivations with release headings and updated scope, and omit optional corollaries outside the machine-checked scope. The proof implementation can use equivalent alternative derivations.

The finite-temperature analytical exposition is derived from the corresponding 2026-12-29 manuscript in the pinned original snapshot. The final physical square-torus statement and hypotheses are in `evidence/pr104_final_statement.txt`; exact source versions are in `evidence/SHA256SUMS`. The general QBP/locality lemmas used here have been connected to the actual CAR Hamiltonian and finite-temperature trace, rather than treated as assumptions.

The weak-breaking analytical exposition is derived from the pinned 2026-12-29 research manuscript. Its density-conversion proof has been replaced by the verified direct finite-volume Gaussian/CAR variance argument, avoiding an assumption of an infinite-volume pressure limit or positive compressibility. The published mean-density result is conditional only on the stated microscopic model and conventional BKT criterion, not on any unproved thermodynamic or Ward input.
