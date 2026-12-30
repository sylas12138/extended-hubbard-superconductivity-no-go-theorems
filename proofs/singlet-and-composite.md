# Absence of spin-singlet pair and local even-charge condensates in extended half-filled Hubbard models

These notes prove repository Theorems 1 and 2, the singlet part of Theorem 1 and the pure-annihilation case of Theorem 2 in the paper. The local labels A and B in the derivation refer to those two statements. See the [full correspondence](../README.md#correspondence-with-the-paper), [formal statements](../evidence/combined-63-targets.txt) and [source attribution](../PROVENANCE.md).

## 1. Statement, physical scope and prior

Consider a connected bipartite graph with $V$ vertices and uniformly bounded degree. The Hermitian hopping matrix $K$ is supported on the edges, with $0<t_{\min}\le |K_{ij}|\le t_{\max}$ there. Its phases are arbitrary and spin independent. The real symmetric matrix $W$ has fixed graph range, uniformly bounded absolute row sums and $W\succeq w_{\min}I$ for a fixed $w_{\min}>0$. The centered Hamiltonian is

$$
H=\sum_{ij,\sigma}K_{ij}c^\dagger_{i\sigma}c_{j\sigma}+
\frac12\sum_{ij}W_{ij}(n_i-1)(n_j-1). \tag{1}
$$

Take any normalized ground state $\psi$ in the sector $N=V$, with no spin restriction. Odd $V$ is allowed. For purely on-site coupling $W_{ii}=U_i$, the centered term is $U_i(n_{i\uparrow}-1/2)(n_{i\downarrow}-1/2)+U_i/4$.

**Theorem A (repository 1).** Set $b_{ij}=(c_{j\downarrow}c_{i\uparrow}-c_{j\uparrow}c_{i\downarrow})/2$ and $D_{ij,kl}=\langle b_{ij}^\dagger b_{kl}\rangle_\psi$. Then $\lambda_{\max}(D)/V\to 0$ uniformly over the graphs, couplings and ground states with the stated bounds. All ordered pairs occur, with no restriction on their internal distance.

**Theorem B (repository 2).** Fix $p\ge1$ and radius $r$ as $V$ grows. Let $O_i$ be a spin scalar of norm at most one supported in the ball of radius $r$ about $i$ and composed solely of products of $2p$ annihilation operators. The largest eigenvalue of $(\langle O_i^\dagger O_j\rangle_\psi)_{ij}$ divided by $V$ vanishes uniformly, including over the operator family. The [companion proof](dressed-and-triplet.md) extends the result to dressed operators of nonzero even charge.

On the square lattice the sufficient condition $U>4|V_1|$ includes both attractive and repulsive nearest-neighbor density interactions. It allows $U=8t$, $V_1=-1.5t$ even in the presence of orbital flux. The strict bound leaves equality open. These results decide neither the charge gap nor transport. They do not cover doping, same-sublattice hopping or a growing composite radius.

### Related results

- [Fauseweh](https://arxiv.org/abs/2612.34872v1) excludes pair ODLRO in every spin channel and at arbitrary pair separation for real unit hopping and repulsive on-site interaction on a connected bipartite graph. We use his local overlap and weak measurement arguments. For the extended model, the triplet conclusion retains a fixed internal radius.
- Related results concern [spin and charge gaps](https://doi.org/10.1103/PhysRevB.58.7612), [charge and pairing susceptibilities](https://doi.org/10.1016/j.physleta.2010.04.065), [charge susceptibility for Coulomb interactions](https://arxiv.org/abs/1405.0112) and [flux selection](https://arxiv.org/abs/cond-mat/9410025).
- [Tasaki and Watanabe](https://doi.org/10.1103/PhysRevB.104.L180501) relate ODLRO to the charge gap. The sufficient gap condition of [Grover](https://arxiv.org/abs/2612.19847v1) on the square lattice at zero flux and uniform hopping is $U/2-4|V_1|>4(1+\sqrt 2)t$. At $U=8t$ and $V_1=-1.5t$ that condition fails, while the strict positivity bound above holds.
- For charge-four ordering in other models see [Soldini, Fischer and Neupert](https://doi.org/10.1103/PhysRevB.109.214509) and [Jin, Li and Zhou](https://arxiv.org/abs/2609.24445v2).

## 2. Reflection positivity generalization (complex hopping, extended W)

Let η_i=±1 for sublattice. u_i=c_{i↑}, h_i=η_i c†_{i↓}. CAR as usual. Spinless Fock basis with annihilation a_i,N_i=a†_i a_i, parity Π. Use Fauseweh Lemma B1 unitary Fock→HS matrix C:
 u_i: C→Π a_i C; u_i†: C→a_i†Π C;
 h_i: C→Π C a_i†; h_i†: C→Π C a_i.
The CAR and basis argument do not require real K. Since η_iη_j=-1 on hopping edges, down hopping K_ij c†_{i↓}c_{j↓}=K_ij h_j†h_i acts as C→K_ij C a_i†a_j, with *exact same complex coefficient* as left up term. This is why arbitrary orbital flux allowed, not complex conjugating the right K again. Density n_i-1 becomes N_i C - C N_i, hence interaction produces left/right same-species density quadratic plus cross density. In matrix representation H-E (E=min over full Fock) is
 ℒ(C)=T C+C T-Σ_{ij} W_ij N_i C N_j,
 T=Σ K_ij a_i†a_j +(1/2)Σ W_ij N_i N_j -(E/2)I.             (2)
T Hermitian, ℒ is selfadjoint, preserves adjoints (W real symmetric), nonnegative in HS quadratic form ℰ(C)=<C,ℒC>. Original N maps to V C + [ΣN_i,C]. No PH real-hopping symmetry assumption beyond bipartite support.

Factor W=B^T B, B real, write cross CP map Σ_α M_α C M_α with M_α=Σ_i B_{αi} N_i Hermitian. M_α need not be local/bounded independently of V, but positivity argument below never uses its norm. For PSD M,M' orthogonal (MM'=0), T terms trace vanish and
 <M,ℒ(M')>=-Σ_α ||M^(1/2) M_α M'^(1/2)||_2² <=0.           (3)
Same for 2×2 block matrices by M_α⊕M_α, T⊕T, ℒ entrywise. For unit C set P=(CC†)^1/2, Q=(C†C)^1/2, X=[[P,C],[C†,Q]], Y=[[P,-C],[-C†,Q]], via singular decomposition X,Y≥0, XY=0, ||X||_2=||Y||_2=2, ||P||_2=||Q||_2=1. ℰ(X)=ℰ(Y)=ℰ(P)+ℰ(Q)+2ℰ(C), ℰ(X-Y)=8ℰ(C). From (3), ℰ(X)≤4ℰ(C), ℰ(P)+ℰ(Q)≤2ℰ(C). (Exactly B3.)
For full-Fock ground C, P is PSD nonzero ground matrix. Some positive diagonal <I|P|I> gives nonzero original N=V component (basis |I><J| has N=V+|I|-|J|). Since N conserved, N=V sector attains E. Hence every canonical half-filled ground state lies at full-Fock bottom (needed for charged trials); no assertion that other sectors are gapped.

## 3. Local overlap null lemma strengthened to local number-preserving algebra

Let sequence of finite systems and normalized ξ with Γ=<H-E>_ξ=ℰ(C)->0. Work with X,Y above. Define real symmetric bilinear form θ(A,B)=Re Tr(X A Y B†), θ(A)=||X^(1/2) A Y^(1/2)||_2². All A,B lifted as block diagonal. |θ(A,B)|²≤θ(A)θ(B), θ(B)≤4||B||², θ(I)=0. A 'local polynomial' here means bounded number of terms, coefficients and factors of E_xy=a_x†a_y (including I), with bounded cardinality of support; endpoints may be spatially separated. Local polynomial sequences have these bounds uniform in volume, not necessarily fixed positions. Density finite range, hopping bounded degree: [T,A] remains local polynomial (one-body commutator CAR plus number products). For local A,B let 𝒯(M)=A M B†. Then

$$
[\mathcal L,\mathcal T](M)=[T,A]MB^\dagger+AM[T,B]^\dagger
-\sum_{ij} W_{ij}\big(N_i A M B^\dagger N_j-A N_i M N_j B^\dagger\big). \tag{4}
$$

Only terms with i touching A support or j touching B support remain; finite interaction-range and bounded graph degree give uniform finite polynomial and superoperator norm bound. (Even row sum bound suffices for norm, but exact closure uses finite range.) This extends source E2 to polynomials and general W.

Fix any site k, 𝒩_k(M)=N_k M N_k, choose b=w_min>0 (or smaller). ℒ_b=ℒ+b𝒩_k nonnegative selfadjoint. It has same sign property (3), because W-b e_ke_k^T≥0. Hence resolvent R_b=(I+sℒ_b)^-1 maps PSD to PSD. Proof: for M≥0 solution Z=R_b M is Hermitian. Decompose Z=Z_+-Z_-; test equation with negative part Z_-. RHS ≥0, LHS ≤-||Z_-||² via orthogonal positivity inequality plus nonnegative ℰ_b, so Z_-=0. Also R_b contraction, and R0 residual by spectral theorem ||(R0-I)X||²≤sℰ(X)≤4sΓ (same Y). Exact identity
 𝒯 R0 - R_b 𝒯 = s R_b ([ℒ,𝒯]+b𝒩_k𝒯) R0 .                    (5)
With b=0,s=1, test between X,Y and use R0 closeness, bounded commutator (4) to get $\operatorname{Re}\langle X,[\mathcal L,\mathcal T]\big(Y\big)\rangle\to 0$. (Source E4.)

Call A null if θ(A)->0. If A is local null, left multiplication by N_k preserves null: 𝒯(M)=A M A†, 𝒦=[ℒ,𝒯]+b𝒩_k𝒯 bounded; (5) gives
 s <R_b X,𝒦 R0 Y>=<X,𝒯 R0 Y>-<X,R_b 𝒯Y> <= θ(A)+o(1)
for fixed s>0 because R_b,𝒯 preserve PSD. All inner products real. R0-R_b=s b R_b 𝒩_k R0 hence norm≤s b. Replacing R_b by R0 costs at most 4s b ||𝒦|| in the tested expression after division by s. Replacing R0 X,Y by X,Y costs o(1). E4 cancels [ℒ,𝒯] in limit, leaving b limsup θ(N_k A)<=4s b c_* for uniform c_*=bound ||𝒦||; s→0. Thus N_k A null. Right multiplication similarly exchange X,Y and take adjoint. (Precisely E5 but b not onsite U.)

The collection of null sequences is a complex linear subspace under the seminorm and is closed under uniformly bounded scalar coefficients. In the commutator estimate below only incident support pairs contribute; finite range, bounded degree and fixed support bound their number. If A local null, [T,A] null: for arbitrary local B, test (4) using E4. θ(A,[T,B])→0 by Cauchy; each cross term θ(N_i A,N_j B), θ(A N_i,B N_j)→0 by previous null multiplication and bounded B. Thus θ([T,A],B)→0. Choose B=[T,A] (local), proving. (E6.) All real θ, complex polynomial coefficients allowed.

**New closure step:** for every local null A, left multiplication by [T,N_i] preserves null because [T,N_i]A=[T,N_i A]-N_i[T,A] and both terms null. Therefore left [N_j,[T,N_i]] also preserves null (composition/difference of null-preserving maps). T's same-species density quadratic commutes with N_i, so for adjacent j≠i,
 [N_j,[T,N_i]]=K_ji E_ji+K_ij E_ij.
Left multiply N_j to isolate K_ji E_ji (N_j E_ji=E_ji, N_j E_ij=0); divide by nonzero K_ji, inverse bounded by t_min^-1 even complex. Thus left multiplication by any oriented hopping-edge E preserves null. Along bounded-length simple path extend to E_xy using commutator [E_xz,E_zy]=E_xy for distinct x,z,y and composition of null-preserving maps. Diagonal E_xx=N_x already. Consequently any bounded-degree polynomial of E_xy with bounded coefficients and all involved endpoints of bounded mutual graph distance is null itself (start from I null and left multiply). This strengthens Fauseweh E1 beyond a single E_ij, and handles diagonal density terms automatically. Every number-conserving normal-ordered local polynomial of a,a† is a finite linear combination of products of E (reorder products of E by CAR inductively, subtract contractions). Uniform bounds on support size and coefficients imply this is precisely the allowed class.

For fixed L, number of factors, support size and coeff bound, the statement θ(A)→0 as Γ→0 is uniform over graph/positions/operators: otherwise take violating sequence with Γ≤1/n. No explicit rate (same compactness style as original). Distances need bounded for the closure proof; local polynomial class used by E2 is broader. This avoids circular assuming [T,A] null requires bounded distances of its endpoints; proof of [T,A] only requires local polynomial and null A.

## 4. Generalized polar second moment

For local or nonlocal spinless A,D, SVD C=UΣV† yields
 |Tr(C† A C D)|² <= ||D||² Tr(P A P A†).                      (6)
Proof: factors Σ^1/2 U† A U Σ^1/2 and Σ^1/2 V† D V Σ^1/2; HS Cauchy and ||Σ||_2=1; valid any A,D, complex. Sum over Q_i represented by C→A_i C D_i, ||D_i||≤1. For segment I length m, r_I=Re (1/m)Σ<Q_i>; β_i(M)=A_i M A_i†, B_I=m^-1 Σβ_i. Convexity squares then HS gives
 |r_I|^4 <= ||B_I(P)||_2².                                    (7)
Let R_i be physical operator mapping C→β_i(C), R_I average. With E=A_i†A_j, direct HS expansion of θ(E) yields
 ||B_I(P)||²+||B_I(Q)||²-2||R_I ξ||² = m^-2 Σ_{ij∈I} θ(A_i†A_j).    (8)
Exactly Fauseweh F1 except generalized A_i, no locality yet. For each fixed m, choose segment of m consecutive vertices in Sekanina cyclic ordering (distance between all centers≤3(m-1)). If A_i has bounded local support radius R and is pure p-annihilator with bounded coefficients, any A_i†A_j is number preserving, polynomial in E inside union of supports, mutual distances≤3(m-1)+2R. Section 3 gives RHS→0 uniformly when Γ→0. In p=1 arbitrary-range proof, use A_i=a_i rather than full nonlocal orbital, still E_ij local overlap. Combining (7),(8):
 |r_I|^4 <= 2 ||R_I ξ||² + o_m(1),                             (9)
where for each fixed m o_m→0 as Γ→0 independent volume. No arbitrary distance limit before taking low energy.

## 5. Composite singlet basis and tensor zero lemma (charge 2p)

General O_i: pure 2p-annihilator on M<=Mmax orbitals in fixed-radius ball, spin scalar, norm≤1. It is finite linear combination (uniform basis coefficient bound depending Mmax,p only) of terms
 Q_i=z_i ∏_{l=1}^p d_{i,l,↓} d_{i,l,↑},     d_{i,l,σ}=Σ_x v_{i,l}(x)c_{xσ},    ||v_{i,l}||₂<=1, |z_i|<=1,
after rescaling coefficients. Each term individually SU2 scalar. Spatial orbitals may be complex, overlaps arbitrary, fixed support. Show spanning self-contained: coefficient tensor over spatial tuples and 2p spin factors can be SU(2)-averaged without altering scalar operator, since fermion map equivariant. Spin-invariant tensors spanned by products of two-spin epsilon singlets: noncrossing perfect matchings on 2p sites number Catalan, each product singlet contains its canonical Dyck spin word (up at left endpoints, down at right) nonzero; any flipped orientations produce lexicographically smaller word (up>down). Thus triangular independence on those words. Dimension of singlet subspace = binom(2p,p)-binom(2p,p-1) = Catalan (compare S_z=0 and S_z=1 weight multiplicity of integer-spin irreps), hence spanning. Reorder fermion factors with signs, obtains product of bond singlets b_xy. For distinct x,y polarization
 b_xy=1/2 [d_+↓ d_+↑ - d_-↓ d_-↑], d_±=(c_x±c_y)/sqrt2
(onsite b_xx direct). Thus finite product basis of same-orbital singlets spans. Operator norm bounds coefficient-vector norm of pure annihilator because Q†|vac> is that vector in antisymmetric basis and ||Q†|vac>||≤||Q||. Choose finitely many basis terms for each fixed M and p; finite-dimensional norm equivalence gives uniform K,C bounding the number and magnitude of decomposition coefficients. Can pad number of terms across centers, no N-dependent constants. No assertion orthogonality of orbital products.

For such a Q_i, PH transformation gives matrix action C→A_i C D_i with A_i product of p annihilators a(v_l), D_i reversed product of a(η v_l) with scalar z_i (sign conventions from h†u map), ||A_i||,||D_i||≤1. Associated β_i(C)=A_i C A_i† maps to physical
 R_i=∏_{l=1}^p h(overline v_l) u(v_l)
    =∏_l [Σ_{x,y} η_x overline v_l(x) v_l(y) c†_{x↓} c_{y↑}],    (10)
same order as A, all even bilinears. Each one transforms as m=-1 component spin-vector, so R_i is pure lowest weight rank p tensor (or zero).
Explicitly choose S=[[a,b],[-bar b,bar a]] ∈SU2, |a|²+|b|²=1, physical global spin unitary W_S with W_S† c W_S=S c. S† σ^- S = [[-ab,-b²],[a²,ab]], all entries degree 2 homogeneous in a,b. Product (10) shows
 W_S† R_i W_S=Σ_{k=0}^{2p} a^{2p-k} b^k R_{i,k},
 with R_{i,0}=R_i. Each coefficient is local, charge-neutral, norm bounded by explicit finite combinatorial constant e.g. (8Mmax²)^p, independent V; no need optimize. Set T_{i,k}=R_{i,k}/sqrt(binom(2p,k)) and choose common fixed scaling κ_p,R≥1 so ||T_{i,k}/κ||≤1. Group action on polynomial coefficients k is symmetric-power unitary representation (first row of S G is (a,b)G, symmetric tensor basis binomial sqrt normalized; inverse/conjugate representation if reversed convention is still unitary). Consequently the **sum of squared mean moduli** Σ|<T_{I,k}>/κ|² invariant under simultaneous global spin rotation for every averaged I. Real/imag Hermitian components J_{I,k}^{(r,i)} of T/κ each have norm≤1. They are averages of bounded support local even operators at centers i.

For any state ξ, polynomial <W_S† R_I W_S> in a,b homogeneous degree 2p≥2. A nonzero homogeneous complex polynomial of positive degree in two variables has a projective zero (set a=1 and use fundamental theorem; if constant in b then zero at a=0). Normalize a,b to length1, giving SU2 rotation with <R_I>_{ξ'}=0. If polynomial zero identically choose identity. This holds for complex tensor expectation with arbitrary spatial phases; no need Hermitian/quadrupole assumption. r_I is exactly invariant (Q_i spin scalar); Γ invariant because original spin-independent H commutes global spin rotations. Mean tensor norm invariant as just proved. Choose rotation first, then apply (9) to rotated low-energy ξ' uniformly. If r_I≥a>0, choose Γ≤ε_m small enough that error in (9)≤a^4/2; then ||R_I ξ'||²≥a^4/4. With Re/Im R_I means zero, ||R_I ξ'||²≤2(Var(Re R_I)+Var(Im R_I)). Hence some Hermitian tensor component J (k=0 Re or Im) has Var>= b=a^4/(16κ²)>0, independent m. This is the generalization of original Lemma 2. We never need η pseudospin symmetry. Orbitals and z_i may vary i and V within fixed support bounds, no translational assumption.

Why a general scalar local O_i can reduce to above family for macroscopic Gram test: if λ_max(G)>=ρ V, Gram equality λ=max_||φ||=1 Σ|<φ,O_iψ>|². Let a_i=<φ,O_iψ>, |a_i|≤1, F=(1/V)Σ a_i* O_i has ||Fψ||>=ρ, ||F||≤1. Decompose O_i uniformly as Σ_{α=1}^K c_{iα} P_{iα}, products P normalized and |c|<=C (take C≥1). Then some α gives ||(1/V)Σ (a_i* c_{iα}/C) P_{iα}ψ||>=ρ/(KC). Replace family by those weighted products, norm bound1 and same charge/support. Theorem for arbitrary such product family then contradicts. This reduction does not assert spin-triplet composites or general nonlocal high-order RDM bounded.

## 6. Ground-state trial and weak-measurement contradiction for Theorem B

Suppose a product-family F=V^-1 Σ Q_i has ||Fψ||>=ρ>0 along unbounded V, as reduction above. Norm F≤1, charge lowers by 2p. Construct χ=(ψ+Fψ)/sqrt(1+||Fψ||²). Number sectors orthogonal, <F>χ=||Fψ||²/(1+||Fψ||²)>=ρ²/2=c. Because ψ minimizes full Fock H by section 2,
 Γ(χ) <= <Fψ|(H-E)|Fψ> <= <ψ|[F†,[H,F]]|ψ> <= C/V.          (11)
Last bound: H decomposes finite-range even terms with uniformly O(V) support incidences, Q_i centered fixed-radius even operators, disjoint commute in CAR. In double sum over i,j and H terms, only triples with H term touching supp Q_i and Q_j touching union can contribute; at most O(V) (uniform bounded degree, radii), each norm ≤4||h_X||, prefactor V^-2. Thus *absolute total* excitation O(1/V), not energy density. Earlier ground lemmas require total. No new numerical calculations.

Source cyclic ordering: graph vertices can be enumerated cyclically so consecutive distance≤3 (Fauseweh D1). Every center appears in m consecutive segments length m. For each fixed m≤V, some segment I has r_I(χ)=Re (1/m)Σ<Q_i>χ>=c. Segment center order has diameter bounded for fixed m; supports R. It follows for all fixed m and arbitrarily large V we have Γ small with r≥c.

Set d_T=2(2p+1) real Hermitian tensor mean components, a=min(c/[2(d_T+1)],1)>0 and S_I(ξ)=r_I(ξ)+ a Σ_{j=1}^{d_T} <J_{I,j}>² ≤1+a d_T. S invariant under global spin rotation. If S≥(d_T+1)a then r≥a. By section 5, at sufficiently low total excess there is rotated ξ' same S,r,Γ with Var of one norm≤1 component J≥b constant. Weakly measure it via K_\pm=sqrt(I/2±J/4), w_\pm=||K_\pm ξ'||²>=1/4, ξ_\pm=K_\pm ξ'/sqrt w. Exactly
 w_\pm (<J>_\pm-<J>)=± Var(J)/4,
 E_w[(<J>_\pm-<J>)²]≥b²/4.
For Hermitian O (D_I=(1/2m)Σ(Q_i+Q_i†), H, each J component), E_w<O>_\pm-<O>=-1/2 Σ< [K_\pm,[K_\pm,O]]>. Norm of each double comm ≤1/16||[J,[J,O]]|| (source Lemma H1; follows from positive K>=1/2 and Sylvester map A(M)=KM+MK applied twice, K²=I/2±J/4). Therefore average disturbance ≤e_m=C/m: for H at most O(m) incident triples as (11) with J average 1/m twice; for local averages D_I,J_k number overlapping centers O(m), first comm norm O(1/m), use ||J||≤1 for second. All constants uniform in V,m,operators. H density interactions need not commute composite J, finite range is enough. For chosen J squared-mean gain ≥ b²/4−2e_m; for other components ≥−2e_m by convexity and bounded means; r disturbance≥−e_m. Some same branch ξ_* satisfies
 S_I(ξ_*) >= S_I(ξ) + a b²/4 − (1+2a d_T)e_m,
 Γ(ξ_*) <=4(Γ(ξ)+e_m),
because Γ nonnegative and each probability≥1/4. Choose γ=a b²/8, large m makes first gain ≥γ.

Complete contradiction exactly as Fauseweh with revised threshold: for each m restrict to V≥V_m≥m, Γ≤ε_m≤1/m sufficiently small for section 5, S≥(d_T+1)a. Set M_m=sup S over all such allowed graphs/operators/states, M_*=inf_m M_m. Trial χ makes every feasible nonempty, M_m≥c≥(d_T+1)a. Choose k with M_k<M_*+γ/2; choose m multiple k large so V≥m≥V_k, (1+2a d_T)e_m≤γ and 4(ε_m+e_m)≤ε_k. Pick near-sup ξ, S>M_m−γ/2. Rotation/conditioning yields S_I(ξ_*)>M_*+γ/2>M_k, Γ≤ε_k. Partition I into disjoint k-segments I_q. r averages, tensor means average, squared norm convex ⇒ S_I≤max_q S_{I_q}. Then some admissible k-segment gives S>M_k, contradiction. This closes for any fixed p,R and inhomogeneous families, even if local cluster geometries vary by site/V. Combined reduction section 5 proves B. Higher spin-p order parameter is only a proof device, no assertion of physical spin-nematic existence.

## 7. Arbitrary-range charge-2e singlet (Theorem A)

Use pair Gram maximizer φ with A_ij=<φ,b_ijψ> and Σ|A_ij|²≥ρ V. For any row normalized orbital f, ||Σ_j f(j) b_ij||≤1 since b average of two products of normalized single-fermion operators. Thus all rows of A have ℓ² norm≤1 (dual norm) and columns too by b symmetric. f_ij=A_ij*. F=V^-1 Σ f_ij b_ij norm≤1, ||Fψ||>=ρ; symmetric f implies F exactly equals V^-1Σ f_ij c_{j↓}c_{i↑} (single opposite-spin term). [H,F] charge−2. Fauseweh Lemma C1 CAR double-comm bound O(V^-1/2) applies to hopping with complex amplitudes and extended finite-range density: each field operator commutator with V F bounded by 2 from row/col ℓ²; nested commutator bounded by 4 sqrt V (ℓ¹ row bound); each even monomial degree≤4 gives O(sqrt V); sum absolute coefficients O(V) via W, max degree, tmax. Divide V² => O(V^-1/2). Trial χ has <F>≥ρ²/2, Γ→0 exactly as (11).

Now segment Q_i=Σ_j f_ij b_ij spin scalar, first-site i anchored but second orbital unrestricted. Write Q_i=(P_i+P'_i)/2 with P_i=Σ f_ij c_{j↓}c_{i↑}, P'_i=-Σ f_ij c_{j↑}c_{i↓}. F2/section 4 for P_i has A_i=a_i, D_i arbitrary bounded, R_i=η_i S_i^-; overlap E=A_i†A_j local for fixed segment. Use physical spin rotation Xi so mean staggered J_I=(1/m)Ση_i S_i aligns z; segment singlet r unchanged. If r≥a, at least one of |avg<P_i>| or |avg<P'_i>|≥a. For P, (9) and zero Jx,Jy means gives max variance≥a⁴/(16) after choosing δ≤a⁴/2. For P', spin π-rotation exchanges labels and aligns mean along ±z; bound identical, same invariance of sum variances; can work in that rotated state. Use original 3-component J vector squared-mean invariant functional. Weak measurement commutators with possibly long-range P_i: any averaged staggered J obeys ||[J,c_σ(f)]||≤||f||₂/(2m) by CAR regardless orbital range; Leibniz on two fields yields O(1/m), then double comm O(1/m). H hopping terms contribute O(1/m), all density interactions commute J. Thus original weak measurement proof and supremum contradiction (section 6 with 3 components) apply. This proves A for arbitrary singlet pair internal extent. We do NOT use this to extend B to arbitrary nonlocal quartets; proof of local overlap for A_i†A_j in B would not control long-range orbital endpoints.
