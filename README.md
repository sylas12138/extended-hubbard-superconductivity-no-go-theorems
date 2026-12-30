# Superconducting order in the extended half-filled Hubbard model: no-go theorems

**Xiangyu Ma**

*ByteDance Seed, Beijing 100098, China*<br>
*School of Physics and Technology, Wuhan University, Wuhan 430072, China*

[v1.1.0](https://github.com/sylas12138/extended-hubbard-superconductivity-no-go-theorems/releases/tag/v1.1.0) · 30 December 2026

**New in v1.1.0.** Theorem 1 covers the [full two-particle density matrix](evidence/replay-unrestricted/targets.txt#L897), including arbitrary spin mixing and pair orbitals whose size grows with the system. Appendix D removes the fixed triplet range used in [v1.0.0](https://github.com/sylas12138/extended-hubbard-superconductivity-no-go-theorems/releases/tag/v1.0.0). The higher-charge results still concern local spin scalars.

**[Rigorous constraints on superconductivity in Hubbard models at and near half filling](paper/hubbard.pdf)**

[Read the paper (PDF)](paper/hubbard.pdf) · [LaTeX source](paper/main.tex) · [Theorem correspondence](#correspondence-with-the-paper) · [Kernel replay](evidence/replay-unrestricted/README.md) · [Licensing](#licensing)

Appendix I compares the analytic and formal proofs. The manuscript builds from the single file [paper/main.tex](paper/main.tex) with pdfLaTeX.

## Abstract

We extend the zero-temperature exclusion of superconducting off-diagonal long-range order in the half-filled repulsive Hubbard model to a class of bipartite Hamiltonians with complex hopping amplitudes and finite-range density interactions. For a uniformly positive definite charge interaction we exclude pair condensation for every spin and orbital wavefunction, including orbitals whose size grows with the sample. We also exclude condensation of local charged spin scalars, including charge-$4e$ and higher even-charge composites. The results do not require a charge gap, magnetic order, or translation invariance. At every fixed positive temperature, we also bound the equilibrium transverse charge stiffness on the half-filled square torus by zero in the thermodynamic long-wavelength limit. Finally, for the real square-lattice Hubbard model near the eta-symmetric point, including small diagonal hopping and small density deviations, the conventional BKT transition temperature must tend to zero on approaching half filling and zero diagonal hopping. The main statements have been formalized in Lean 4.

| Regime | Hamiltonian | Ensemble |
|---|---|---|
| Zero temperature | Connected bipartite graph, complex opposite-sublattice hopping, strictly positive finite-range charge form | Canonical half filling |
| Positive temperature | Nearest-neighbor square torus, complex hopping, positive semidefinite finite-range charge form | Canonical half filling or centered grand canonical |
| Weak symmetry breaking | Real square Hubbard, homogeneous onsite interaction, small real diagonal hopping and centered chemical potential | Grand canonical, including mean-density formulation |

## Correspondence with the paper

The paper groups the results by observable. The links below open the exact Lean statements in the [verified source revision](https://github.com/sylas12138/extended-hubbard-superconductivity-no-go-theorems/tree/f36d1ece59d2b572c52f3a75e1f48d2e1dc42d14).

| Paper | Repository | Lean statements |
| --- | --- | --- |
| Theorem 1 | 1 and 4 | [Singlets at all distances](evidence/replay-unrestricted/targets.txt#L1), [unrestricted triplets](evidence/replay-unrestricted/targets.txt#L842) and [the full matrix](evidence/replay-unrestricted/targets.txt#L897) |
| Theorem 2 | 2 and 3 | [Pure annihilators](evidence/replay-unrestricted/targets.txt#L117) and [dressed charged spin scalars](evidence/replay-unrestricted/targets.txt#L373) |
| Theorem 3 | 5 | [Half-filled transverse charge response](evidence/replay-unrestricted/targets.txt#L580) |
| Theorem 4 | 6 | [Finite-volume charge curvature near half filling](evidence/replay-unrestricted/targets.txt#L675) |
| Corollary 1 | 6 | [BKT temperature limit at prescribed mean density](evidence/replay-unrestricted/targets.txt#L786) |

The manuscript and Lean sometimes prove the same estimate differently. Examples include the [discrete product for the thermal trace](NoGo/Gibbs.lean), the [two-frequency interpolation for diagonal hopping](NoGo/WeakInterpolation.lean) and the [finite-volume number variance bound](NoGo/ActualCompressibility.lean). Appendix I of the paper compares the approaches. The [kernel replay](evidence/replay-unrestricted/README.md) covers the Lean declarations. The physical criterion identifying a conventional BKT phase is an input to the [temperature bound](NoGo/DensityBKT.lean).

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

All bounds above are independent of $V$. The assumptions allow bond disorder, orbital magnetic flux, and strictly positive extended charge-interaction matrices. For example, on the half-filled square lattice let $W=U I+V_1 A$, with $A$ the nearest-neighbor adjacency matrix. Since $\|A\|\le 4$, the bound $W\succeq (U-4|V_1|)I$ applies to either sign of $V_1$. Thus the ground-state results include nearest-neighbor attraction when $U>4|V_1|$. For $U=8t$ and $V_1=-1.5t$ the lower bound is $2t$. The equality $U=4|V_1|$ falls outside this strict positivity argument.

## Zero-temperature results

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

**Theorem 4 (Triplet pairs of arbitrary extent).** The joint Gram matrix of the three spin-triplet components on all ordered site pairs has largest eigenvalue $o(V)$, uniformly over admissible ground states. Neither a pair radius nor a common orbital profile is required.

For the full spin-orbital two-particle density matrix, set $A_{i\sigma,j\tau}=c_{j\tau}c_{i\sigma}$ and $\Gamma^{(2)}_{ab}=\langle A_a^\dagger A_b\rangle_\psi$. With both orientations counted, Theorems 1 and 4 give

$$
\lim_{V\to\infty}\sup_\psi\frac{\lambda_{\max}(\Gamma^{(2)})}{V}=0.
$$

The [spin decomposition](NoGo/TripletFull.lean) permits singlet–triplet mixing. The fixed support assumption still applies to the higher-charge composites of Theorems 2 and 3. These zero-temperature statements require half filling, bipartite hopping and $W\ge w_0 I$ with a uniform $w_0>0$.

## Positive-temperature result

**Theorem 5 (Static transverse charge stiffness).** Consider an even square torus of linear size $L$, with nearest-neighbor spin-independent hopping (arbitrary complex coefficients of uniformly bounded magnitude) and centered density interaction $W\succeq0$ of fixed finite range and uniformly bounded absolute row sums. Unlike Theorems 1–4, no strictly positive lower bound on the interaction or the hopping is required here. Work either in the full canonical half-filled sector $N=L^2$ or in the centered grand-canonical ensemble.

Fix $\beta>0$. Couple a charge Peierls field $\theta h$ to the hopping, with $h_{(x,y),\hat x}=L^{-1}\cos(2\pi ny/L)$ and $h_{(x,y),\hat y}=0$. Write

$$
F_{L,n}(\theta)=-\beta^{-1}\log Z_{L,n}(\theta),\qquad
D_{L,n}=\left.\frac{d^2F_{L,n}}{d\theta^2}\right|_{\theta=0}.
$$

For thermodynamic sequences with $n/L\to q$, followed by $q\downarrow0$,

$$
\limsup_{q\downarrow0}\limsup_{L\to\infty}D_{L,n}\leq0.
$$

Thus a conventional finite-temperature BKT phase with positive static transverse electromagnetic stiffness is excluded in this model. The upper bound alone does not prove convergence to zero, exponential clustering, or the absence of all conceivable algebraic correlations with zero stiffness. The result concerns the square nearest-neighbor torus, not a generic finite-temperature theorem on all graphs or at arbitrary doping.

**Theorem 6 (Weakly broken eta symmetry).** Consider the real square-lattice Hubbard model on an even torus with fixed nearest-neighbor hopping $t>0$, homogeneous finite onsite interaction $U$ of either sign, real diagonal hopping $t'$, and centered chemical potential $\mu$, in the full Fock grand-canonical ensemble. Let $J>0$ bound $|t|$, set

$$
\epsilon=\frac{\max(|\mu|,|t'|)}{J},\qquad
x=\max(\epsilon^{1/4},|n|/L,1/L).
$$

For $\epsilon\leq1$ and $x\leq1$, the actual charge free-energy curvature, including the Peierls phase on the diagonal links, satisfies

$$
D_{L,n}\leq \frac{C}{1+\log(1/x)},
$$

with $C$ independent of $L$, $n$, and the weak-breaking parameters, uniformly over any compact interval of positive temperatures. Consequently every fixed positive temperature has a sufficiently small open neighborhood of $(\mu,t')=(0,0)$ in which a conventional charge-$me$ BKT phase is excluded.

A separate finite-volume compressibility result supplies the density conversion: at $t'=0$, for every compact positive-temperature interval and bounded centered chemical-potential interval there exists $c>0$ such that

$$
\operatorname{Var}_{\beta,\mu}(N)\geq cL^2
$$

uniformly over the even square tori. No compressibility or clustering hypothesis is imposed. This does not rule out a zero-temperature Mott gap or assert that $c$ stays nonzero as temperature tends to zero.

Define the **mean hole doping** by $\delta=1-\langle N\rangle/L^2$ in the grand-canonical ensemble. For every fixed charge $m$ satisfying the conventional BKT criterion we obtain

$$
T_{\mathrm{BKT}}(\delta,t')\longrightarrow0
\quad\text{as}\quad(\delta,t')\longrightarrow(0,0).
$$

The density statement uses the conventional compact-phase stiffness criterion with a finite microscopic upper bound on the stiffness, and does not assert a fixed-$N$ result or a numerical exclusion region at finite doping. No quantitative $T_c$ at technologically relevant parameters follows from the non-optimized constants.

## Proofs

The argument develops the spin-reflection and variational approach of [Fauseweh (2026)](https://arxiv.org/abs/2612.34872). Bipartiteness and the positivity of the charge-interaction matrix yield the reflection structure even for complex hopping. The corresponding low-energy charged trial states, local overlaps, and spin fluctuations are used to exclude macroscopic pair occupation. The local higher-charge and triplet results require additional operator-algebra and compactness arguments.

- [Theorems 1–2: singlet pairs and composite condensates](proofs/singlet-and-composite.md)
- [Dressed operators and the fixed-range triplet lemma](proofs/dressed-and-triplet.md)
- [From fixed range to the full two-particle density matrix](proofs/unrestricted-pairs.md)
- [Theorem 5: finite-temperature non-Abelian Ward identity and charge stiffness](proofs/finite-temperature-stiffness.md)
- [Theorem 6: weak eta-breaking and the mean-density BKT limit](proofs/weak-eta-breaking.md)

The positive-temperature argument instead uses uniform real-time locality to control derivatives of quantum belief propagation. A fourth-order non-Abelian Ward identity bounds the transverse spin response, and a spin-reflection partition-function comparison transfers the spin bound to the charge response. For the weakly broken model, a local degree-four Taylor replacement controls the rescaled source, while a spectrally filtered CAR argument supplies a strictly positive finite-volume charge susceptibility and the mean-density conversion.

## Formal verification

The [formal statements and axioms](evidence/replay-unrestricted/targets.txt) give the hypotheses and conclusions of all 70 target declarations. Lean 4.37.1’s kernel checker replayed all 244 project modules on macOS. The original 63 target queries match the [earlier Linux output](evidence/combined-63-targets.txt) byte for byte. The seven new target queries are covered by the [macOS verification](evidence/replay-unrestricted/README.md). See the [verification history](evidence/README.md).

To verify the current checkout with the pinned dependencies, run

```sh
lake exe cache get
python3 verify.py --snapshot
```

## References and attribution

B. Fauseweh, [*Absence of superconductivity in the half-filled Hubbard model*](https://arxiv.org/abs/2612.34872) (2026). The original formal source is available on [Zenodo](https://doi.org/10.5281/zenodo.25394137) under CC BY 4.0. That work excludes arbitrary-range pair ODLRO for the ordinary real-hopping, onsite-repulsion model. Here the focus is on extended charge interactions, complex hopping, local higher-charge order, finite-temperature charge stiffness, and weak symmetry breaking.

T. Paiva et al., [*Critical temperature for the two-dimensional attractive Hubbard model*](https://doi.org/10.1103/PhysRevB.69.184501) (2004), discuss the inverse-logarithmic suppression expected from the effective attractive model near half filling. The weak-breaking result here is an actual microscopic response inequality and a vanishing-temperature limit, not a new quantitative inverse-logarithmic law for $T_{\mathrm{BKT}}$.

Source attribution, changes to the upstream formalization, and version information are in [PROVENANCE.md](PROVENANCE.md). The development used AI-assisted mathematical research and independent review.

## Licensing

| Material | License |
| --- | --- |
| Paper, LaTeX source, mathematical notes and original documentation | [CC BY 4.0](LICENSES/CC-BY-4.0.txt) |
| Original Lean code and Python verification script | [Apache 2.0](LICENSES/Apache-2.0.txt) |
| Benedikt Fauseweh’s upstream Lean proof and adapted portions | [CC BY 4.0](LICENSES/CC-BY-4.0.txt) |

See the [license scope](LICENSE), [upstream notice](LICENSE-UPSTREAM.md) and [provenance](PROVENANCE.md) for mixed-source files and attribution. To cite this release, see [CITATION.cff](CITATION.cff).
