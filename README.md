# Superconducting order in the extended half-filled Hubbard model: no-go theorems

**Xiangyu Ma**

*ByteDance Seed, Beijing 100098, China*<br>
*School of Physics and Technology, Wuhan University, Wuhan 430072, China*

29 December 2026

## Abstract

We extend the zero-temperature exclusion of superconducting off-diagonal long-range order in the half-filled repulsive Hubbard model to a class of bipartite Hamiltonians with complex hopping amplitudes and finite-range density interactions. Spin-singlet pair condensation is excluded without a restriction on the internal pair distance. We also exclude condensation of local charged spin scalars, including charge-$4e$ and higher even-charge composites, and triplet pairs of fixed internal range. The results do not require a charge gap, magnetic order, or translation invariance. The main statements have been formalized in Lean 4.

## Model

Let $\Lambda$ be a finite connected bipartite graph with $V$ sites. We consider

$$
H=\sum_{i,j,\sigma}K_{ij}c_{i\sigma}^{\dagger}c_{j\sigma}
+\frac{1}{2}\sum_{i,j}W_{ij}(n_i-1)(n_j-1).
$$

The assumptions are:

- The vertex degree is uniformly bounded. The spin-independent Hermitian hopping matrix $K$ connects only opposite sublattices; its nonzero edge amplitudes obey $0<t_{\min}\leq |K_{ij}|\leq t_{\max}<\infty$. Their complex phases are arbitrary.
- The real symmetric matrix $W$ has uniformly bounded absolute row sums and fixed finite graph range, and $W\succeq w_{\min}I$ with $w_{\min}>0$.
- $\psi$ is any normalized ground state in the total-particle-number sector $N=V$. No magnetization sector is fixed.

All bounds above are independent of $V$. The assumptions allow bond disorder, orbital magnetic flux, and strictly positive extended charge-interaction matrices. For example, on the square lattice with nearest-neighbor hopping and density repulsion $W_{ii}=U$, $W_{ij}=V_1$ on nearest-neighbor bonds, the positivity condition holds whenever $U>4V_1\geq0$.

## Main results

**Theorem 1 (Spin-singlet pairs).** Define

$$
b_{ij}=\frac{1}{2}(c_{j\downarrow}c_{i\uparrow}-c_{j\uparrow}c_{i\downarrow}),
\qquad D_{ij,kl}=\langle b_{ij}^{\dagger}b_{kl}\rangle_\psi.
$$

Then

$$
\lim_{V\to\infty}\sup_\psi\frac{\lambda_{\max}(D)}{V}=0.
$$

The indices range over all ordered pairs of sites; the bound is uniform over admissible graphs and couplings. In particular, extended singlet pair orbitals, including spatially modulated or chiral ones, cannot have macroscopic occupation.

**Theorem 2 (Local even-charge condensates).** Fix a positive integer $p$ and a graph radius $r$, independently of $V$. For each site $i$, let $O_i$ be a spin-scalar pure $2p$-electron annihilation operator supported in the radius-$r$ ball about $i$, with $\|O_i\|\leq1$. Then

$$
\lim_{V\to\infty}\sup_{\psi,\{O_i\}}
\frac{\lambda_{\max}\big(\langle O_i^{\dagger}O_j\rangle_\psi\big)}{V}=0.
$$

**Theorem 3 (Dressed local charged scalars).** Fix a nonzero integer $p$ and a radius $r$. The Gram-matrix limit in Theorem 2 also holds for local spin-scalar operators with particle-number change $-2p$ and operator norm at most one, allowing both creation and annihilation operators.

**Theorem 4 (Local triplet pairs).** Fix an internal pair radius $r$. The maximal occupation of spin-triplet pair orbitals with internal graph distance at most $r$, including all three triplet components, is $o(V)$, uniformly over admissible ground states.

In particular, excluding conventional pair condensation need not be the end of the argument: local quartet and higher even-charge condensates are excluded as well.

The latter results do not assert bounds on unrestricted nonlocal triplet or higher-particle density matrices. Same-sublattice hopping, doping and the positive-temperature stiffness problem are outside the present results.

## Proofs

The argument develops the spin-reflection and variational approach of [Fauseweh (2026)](https://arxiv.org/abs/2612.34872). Bipartiteness and the positivity of the charge-interaction matrix yield the reflection structure even for complex hopping. The corresponding low-energy charged trial states, local overlaps, and spin fluctuations are used to exclude macroscopic pair occupation. The local higher-charge and triplet results require additional operator-algebra and compactness arguments.

- [Theorems 1–2: singlet pairs and composite condensates](proofs/singlet-and-composite.md)
- [Theorems 3–4: dressed operators and triplet pairs](proofs/dressed-and-triplet.md)

## Formal verification

The source files under [`NoGo/`](NoGo/) use Lean 4.37.1 and a pinned Mathlib revision. The [formal statements](evidence/statements.txt) and [verification record](evidence/README.md) specify the precise hypotheses and corresponding declarations. The Lean proof is allowed to use an equivalent argument, rather than following the exposition line by line.

To reproduce the verification:

```sh
lake exe cache get
python3 verify.py --snapshot
```

## References and attribution

B. Fauseweh, [*Absence of superconductivity in the half-filled Hubbard model*](https://arxiv.org/abs/2612.34872) (2026). The original formal source is available on [Zenodo](https://doi.org/10.5281/zenodo.25394137) under CC BY 4.0. That work excludes arbitrary-range pair ODLRO for the ordinary real-hopping, onsite-repulsion model. Here the focus is on extended charge interactions, complex hopping, and local higher-charge order.

Source attribution, changes to the upstream formalization, and version information are in [PROVENANCE.md](PROVENANCE.md). The development used AI-assisted mathematical research and independent review.
