# Formal verification

The two zero-temperature developments were independently rebuilt at the original pinned source snapshot with Lean 4.37.1 and checked using `leanchecker`. The resulting reports are [singlet and composite](pr97.json) (50 local modules, 10 targets) and [dressed and triplet](pr110.json) (55 local modules, 19 targets).

The public project contains their combined dependency closure: 69 local modules plus the entry module. The [target statements](statements.txt) and [axiom audit](axioms.txt) give the precise formal scope of the 29 declarations. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The [independent Linux build and target audit](combined-linux.json) also passed: 70 modules compiled and all 29 targets checked with only those three axioms. The combined `leanchecker` replay did not finish; it was interrupted to free resources for further formalization. The separate per-development replay reports above are complete.

| Physical result | Main declaration |
|---|---|
| Spin-singlet pair ODLRO | `Hubbard.GraphPair.Singlet.eigenvalue_limit` |
| Pure local charged scalar ODLRO | `Hubbard.GraphPair.Reflect.Extended.pure_sup_limit` |
| Dressed local charged scalar ODLRO | `Hubbard.GraphPair.Reflect.Extended.Triplet.dressed_sup_limit` |
| Fixed-range triplet pair ODLRO | `Hubbard.GraphPair.Reflect.Extended.Triplet.triplet_gram_limit` and `local_triplet_unit_gram_limit` |

To reproduce: install the Lean version in `lean-toolchain`, Python 3.10+, then run `lake exe cache get` and `python3 verify.py --snapshot`. The script validates the snapshot hashes, builds the public root, checks all 29 targets and their axioms, and replays all local compiled modules with `leanchecker`. No finite-temperature conditional theorem is presented as a closed result.
