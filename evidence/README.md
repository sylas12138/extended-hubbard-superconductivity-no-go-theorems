# Formal verification

**Unrestricted-pair extension.** The [macOS replay](replay-unrestricted/README.md) covers all 244 project modules. The [70 target declarations](replay-unrestricted/targets.txt) include the [unrestricted triplet limit](replay-unrestricted/targets.txt#L842) and the [full two-particle density matrix](replay-unrestricted/targets.txt#L897). The first 63 queries agree byte for byte with the historical Linux output.

The remaining sections document the earlier verification history, including the fixed-range triplet theorem.

## Initial zero-temperature release

The two zero-temperature developments were independently rebuilt at the original pinned source snapshot with Lean 4.37.1 and checked using `leanchecker`. The resulting reports are [singlet and composite](pr97.json) (50 local modules, 10 targets) and [dressed and triplet](pr110.json) (55 local modules, 19 targets).

The initial public zero-temperature project contained their combined dependency closure: 69 local modules plus the entry module. The [target statements](statements.txt) and [axiom audit](axioms.txt) give the precise formal scope of the 29 declarations. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The [independent Linux build and target audit](combined-linux.json) also passed: 70 modules compiled and all 29 targets checked with only those three axioms. The combined `leanchecker` replay did not finish; it was interrupted to free resources for further formalization. The separate per-development replay reports above are complete.

| Physical result | Main declaration |
|---|---|
| Spin-singlet pair ODLRO | `Hubbard.GraphPair.Singlet.eigenvalue_limit` |
| Pure local charged scalar ODLRO | `Hubbard.GraphPair.Reflect.Extended.pure_sup_limit` |
| Dressed local charged scalar ODLRO | `Hubbard.GraphPair.Reflect.Extended.Triplet.dressed_sup_limit` |
| Fixed-range triplet pair ODLRO | `Hubbard.GraphPair.Reflect.Extended.Triplet.triplet_gram_limit` and `local_triplet_unit_gram_limit` |

## Expanded release: finite-temperature stiffness

The [independent verification record](expanded-linux.json) documents 136 source modules in the expanded root, with actual root compilation and all 41 target queries successful (standard axioms only). For that earlier expanded release, the original baseline and new physical bridge modules were compiled in Lean 4.37.1; their source-identical compiled dependencies were used for its integrated root. The subsequent complete release below has also passed combined `lake build NoGo`. The mathematical scope of the final declaration was separately reviewed against the original analytical theorem.

- [Exact finite-temperature statement](pr104_final_statement.txt): `Hubbard.Ward.SpinResponse.charge_iterated_physical`.
- [All 41 target statements and axioms](combined-41-targets.txt).

## Complete four-development release

The [Linux record](all-four-linux.json) covers the combined build of 197 modules and the checks of 63 public declarations. These include the finite-volume response, the Hubbard pressure variance lower bound and the mean-density BKT limit. The Linux build reused previously built artifacts for unchanged sources. The record retains the two earlier attempts to obtain a full replay. The first lost its execution environment and the second stopped before replay.

A [separate macOS run](replay-macos/README.md) built every project module from source at [`eb9e7ff`](https://github.com/sylas12138/extended-hubbard-superconductivity-no-go-theorems/tree/eb9e7ffbf07a211e908697e1c58ceef1cd72bfeb) and completed the full kernel replay with Lean 4.37.1. All 197 module names matched the source inventory exactly once. The output of the 63 type and axiom queries agreed byte for byte with the Linux record.

- [Verifier output](replay-macos/verified.json) and [per-module replay log](replay-macos/replay.txt).
- [All final target statements and axioms](combined-63-targets.txt).
- [Weak-breaking final physical statements](pr108_final_statements.txt).
- [Exact principal physical statements across the four developments](final-physical-statements.txt).
- [Source inventory and normalization record](source_public_manifest.json).

For the exact commands and scope of the check, see [Reproduction](replay-macos/README.md#reproduction).
