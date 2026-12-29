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

The [independent verification record](expanded-linux.json) documents 136 source modules in the expanded root, with actual root compilation and all 41 target queries successful (standard axioms only). The original baseline and new physical bridge modules were compiled in Lean 4.37.1, and their source-identical compiled dependencies were used for the integrated root. A fresh standalone full `lake build NoGo` and a full-project `leanchecker` replay of this expanded closure have not yet been run. The mathematical scope of the final declaration was separately reviewed against the original analytical theorem.

- [Exact finite-temperature statement](pr104_final_statement.txt): `Hubbard.Ward.SpinResponse.charge_iterated_physical`.
- [All 41 target statements and axioms](combined-41-targets.txt).

To reproduce: install the Lean version in `lean-toolchain`, Python 3.10+, then run `lake exe cache get` and `python3 verify.py --snapshot`. The script validates the snapshot hashes, builds the public root, checks every public target and their axioms, and replays all local compiled modules with `leanchecker`. The weak-breaking finite-temperature extension is not included.
