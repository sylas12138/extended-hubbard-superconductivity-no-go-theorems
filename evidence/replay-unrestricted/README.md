# Unrestricted pairs · kernel replay

The [source snapshot](https://github.com/sylas12138/extended-hubbard-superconductivity-no-go-theorems/tree/f36d1ece59d2b572c52f3a75e1f48d2e1dc42d14) includes the new triplet argument and its consequence for the complete two-particle density matrix. The recheck used the pinned Lean 4.37.1 toolchain on macOS arm64. The checkout was built incrementally.

- [Run](run.txt) and [verifier output](verified.json). All 244 local modules built, including the root. The [replay](replay.txt) lists each exactly once. The exit status was zero.
- [All 70 target declarations](targets.txt) and [axiom dependencies](axioms.json). The first 63 declarations reproduce the [previous output](../combined-63-targets.txt) byte for byte. The seven additional declarations were checked on macOS.
- [Triplet limit](targets.txt#L842), [spin decomposition bound](targets.txt#L860), [finite-volume full bound](targets.txt#L867), [arbitrary complex coefficients](targets.txt#L881) and [full thermodynamic limit](targets.txt#L897). The last limit takes the supremum over the normalized ground vectors at each volume. No radius, spectral gap, prescribed orbital shape or additional transfer estimate occurs as a hypothesis.
- [Current Lean files](../SOURCE_SHA256SUMS). The paper and the record can change independently of those files.

To reproduce the run in a clone with elan and Python 3.10 or later, use

```sh
git checkout --detach f36d1ece59d2b572c52f3a75e1f48d2e1dc42d14
lake exe cache get
LEAN_NUM_THREADS=3 python3 -B verify.py --snapshot
```

The kernel replays project declarations in their imported environments. Dependencies such as Mathlib are trusted inputs. Interpreting the formal definitions and checking the analytic exposition remain separate responsibilities.
