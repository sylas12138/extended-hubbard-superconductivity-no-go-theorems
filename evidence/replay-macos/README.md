# Kernel replay of all 197 project modules

The full run at [`eb9e7ff`](https://github.com/sylas12138/extended-hubbard-superconductivity-no-go-theorems/tree/eb9e7ffbf07a211e908697e1c58ceef1cd72bfeb) passed on macOS arm64 with Lean 4.37.1. The [verifier output](verified.json) reports `leanchecker_exit = 0` and `same_modules = true`.

| Check | Evidence |
| --- | --- |
| Sources | All 225 entries in the [original snapshot](https://github.com/sylas12138/extended-hubbard-superconductivity-no-go-theorems/blob/eb9e7ffbf07a211e908697e1c58ceef1cd72bfeb/evidence/SHA256SUMS) matched. The [Lean inventory](../SOURCE_SHA256SUMS) contains 197 files including `NoGo.lean`. |
| Build | The [build log](build.txt) records a fresh build of all project modules with cached, pinned dependencies. |
| Declarations | The [types and axioms of all 63 targets](targets.txt) match the [Linux output](../combined-63-targets.txt) byte for byte. The [axioms by declaration](axioms.json) are limited to `propext`, `Classical.choice` and `Quot.sound`. |
| Kernel replay | The [replay log](replay.txt) lists each module once. Its module names agree with both the source inventory and the newly built project `.olean` files. |
| Environment | The [run log](run.txt), [Lean version](version.txt) and [audit](audit.json) give the command, timestamps, toolchain, dependency revisions and comparison results. |

The command `lake env leanchecker -v NoGo` replays the declarations of the project modules with Lean's kernel in their imported environments. This check relies on the pinned dependencies. It does not replay all of Mathlib or establish the correspondence between a physical argument and its formal statement.

## Reproduction

With elan and Python 3.10 or later, run the following in a fresh clone to reproduce the exact source snapshot.

```sh
git checkout --detach eb9e7ffbf07a211e908697e1c58ceef1cd72bfeb
lake exe cache get
LEAN_NUM_THREADS=3 python3 -B verify.py --snapshot
```

The [verification script](../../verify.py) writes `.scratch/verification/verified.json` after checking the replay inventory. Module order can vary. The manifest in the present revision also covers these new records.
