# Formal verification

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

The weak-breaking theorem and the mean-density BKT limit are now included. The [final verification record](all-four-linux.json) covers 197 local modules and 63 public target declarations, including the actual finite-volume curve, the real Hubbard pressure variance lower bound, and the mean-density limit. The actual combined `lake build NoGo` passed (7787 jobs), and all 63 final target queries passed with only the standard axioms. Source-identical baseline artifacts were reused while changed and normalized modules were built from source. The final scope was checked against the physical Hamiltonian, its Peierls phases, the thermodynamic and infrared limit order, and the conventional BKT criterion.

The additional full-project `leanchecker` replay has not been completed. Its first attempt ended when the execution environment disconnected; a subsequent independently downloaded checkout passed the source hashes and restored the official toolchain/cache, but the cold project build was stopped before the replay. Further replay is deferred to local reproduction. Neither attempt changes the successful combined build and target checks above.

- [All final target statements and axioms](combined-63-targets.txt).
- [Weak-breaking final physical statements](pr108_final_statements.txt).
- [Exact principal physical statements across the four developments](final-physical-statements.txt).
- [Source inventory and normalization record](source_public_manifest.json).

To reproduce: install the Lean version in `lean-toolchain`, Python 3.10+, then run `lake exe cache get` and `python3 verify.py --snapshot`. The script validates the snapshot hashes, builds the public root, checks every public target and their axioms, and replays all local compiled modules with `leanchecker`. The original expanded release did not yet include the weak-breaking finite-temperature extension.
