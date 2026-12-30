# Finite-temperature charge stiffness near the eta-symmetric Hubbard point

Xiangyu Ma · 29 December 2026

## 1. Model and main result

Let $L\geq2$ be even. Consider the spin-independent real square-torus Hubbard Hamiltonian, including real diagonal hopping $t'$, with full Fock grand-canonical trace,

$$
H=-\sum_{i,\sigma}\sum_{d\in\mathcal D}t_d(c_{i\sigma}^\dagger c_{i+d,\sigma}+\mathrm{h.c.})
+\frac U2\sum_i(n_i-1)^2-\mu\sum_i(n_i-1).
$$

Take $\mathcal D=\{(1,0),(0,1),(1,1),(1,-1)\}$, with $t_d=t>0$ on axial bonds and $t_d=t'$ on diagonals. The Hermitian conjugate supplies the reverse direction. Index bonds by site and displacement even when distinct periodic images have coincident endpoints at $L=2$.

Here $U$ is any finite homogeneous onsite interaction of either sign, and $\mu$ is centered. Let $J>0$ with $|t|\leq J$, $\epsilon=\max(|\mu|,|t'|)/J\leq1$, and $\gamma=\epsilon^{1/4}$.

The physical probe includes **all** hopping bonds. For an oriented displacement $d$ and wave number $q=2\pi n/L$, its value is

$$
h_{x,x+d}=\frac{d_x}{L}\int_0^1\cos[q(x_y+s d_y)]\,ds .
$$

Let $F_c(\theta)$ be the equilibrium free energy of the actual Hamiltonian with charge Peierls phases $\theta h$. For $x=\max(\gamma,|n|/L,L^{-1})\leq1$, a constant independent of the system size, weak perturbation, and mode number gives

$$
F_c''(0)\leq \frac{C}{1+\log(1/x)}.\tag{1}
$$

The constants are uniform over compact positive-temperature intervals. In particular, for every fixed $T_0>0$, a sufficiently small but open neighborhood of $(\mu,t')=(0,0)$ excludes conventional charge-$me$ BKT phases with the [stiffness and vortex stability conditions](../NoGo/DensityBKT.lean#L220-L234) at each temperature counted as ordered, for all $T\geq T_0$. This statement concerns the thermodynamic transverse response, including the transverse normalization of nonzero modes; it does not require convergence of every finite-volume curvature.

The same exclusion can be expressed in grand-canonical mean density: the supremum of temperatures compatible with this conventional BKT criterion tends to zero as $(\delta,t')\to(0,0)$, where $\delta=1-L^{-2}\langle N\rangle$ is the mean hole doping. At zero twist one chooses $\mu_L$ by $\partial_\mu p_L=-\delta$ and holds it fixed during the twist, as in the [formal definition](../NoGo/DensityMain.lean#L90-L92). This conclusion uses the finite-volume density conversion in §6.

The result is asymptotic. No numerical exclusion interval at $U/t=8$, $\delta=1/8$ or $t'/t=-0.2$ is claimed; no fixed-N finite-temperature result, exponential clustering statement, or nonlocal density-interaction extension follows. The conventional BKT criterion assumes the usual compact phase and vortex stiffness relation, including a finite upper bound on the microscopic stiffness.

## 2. Exact auxiliary orientation trick: all physical links are included

Write the Nambu CAR operators χ_i=(c_i↑,η_i c_i↓†)^T with η_i=(-1)^(i_x+i_y). Particle-hole transform on down spins is a canonical automorphism of the full Fock algebra. For oriented edge (x,y), the hopping before introducing sources becomes χ_x† L_e^0 χ_y+h.c., with

 L_e^0 = diag(K_xy, -η_x η_y* K_yx) = j_e I + D_e.

K is the physical Hermitian hopping matrix (sign of t immaterial below). For real NN j_e=K_xy and D_e=0; for real diagonal t′, j_e=0 and D_e=K_xy σ_z. The centered onsite term is SU(2)-scalar in χ:
 (n_phys−1)² = (n_χ1−n_χ2)² = n_χ−2n_χ1 n_χ2.
The chemical potential is χ_i† V_i^0 χ_i, V_i^0=−μ σ_z. Both D_e and V_i^0 have operator norm ≤J ε, commute with c=−iσ_z/2. A physical electron phase θh multiplies the χ edge by exp(−2θ h c) (down hole sees −θ, transform back). This is true for D_e links as well as j_e links.

Introduce *independent* real anti-Hermitian link source A_e and site orientation F_x, define
 L_e(A,F)=e^(−F_x) L_e^0 e^(F_x) e^(A_e),
 V_x(F)=e^(−F_x) V_x^0 e^(F_x),                                 (2)
and keep the SU(2)-scalar onsite term unchanged. Reverse oriented hoppings given by h.c., so the Hamiltonian H(A,F) is Hermitian. Actual physical response is A_e=−2θh_e c, F=0. The field F is only an auxiliary derivative coordinate, not a changed physical parameter in the asserted response.

Gauge transform χ locally with e^(F_x); a unitarily equivalent Hamiltonian has hopping L_e^0 e^(F_x)e^(A_e)e^(−F_y), onsite V_x^0. Therefore with dF_e=F_y−F_x,
 Z(dF,F)=Z(B(F),0),    B_e(F)=log[e^(F_x)e^(F_y−F_x)e^(−F_y)].      (3)

This is exact around F=0 (local log), using full Fock trace. No spin/particle-number sector projection is invariant under all χ rotations. In (3), all physical hopping terms are included without assuming they were scalar. That is what permits the open-region result. For any fixed axis g∈su(2), F_x=f_x g and B(F)=0 exactly, for arbitrary real f. Charges commute with L_e^0,V_i^0; in addition,
 Z((h+df)c,0)=Z(hc,0)                                            (4)
for any periodic real h,f. This preserves the physical charge gauge response inside the auxiliary family.

## 3. Rescaled source and uniform quantum kernel bounds

Take ε>0, γ=ε^(1/4), and regard (A, Fhat=γF) as independent sources. A combined gradient in axis g is
 G(f,g) = (df g, γ f g) on augmented labels I=edges ∪ vertices.      (5)
W(A,Fhat)=Z(A,Fhat/γ)/Z(0,0), K=-β H; real source derivatives extend complex multilinearly. On the combined gradient along one real axis, W(sG)=1 by (3).

Let order k≤4 derivative of K at zero have m site-orientation slots. When m=0, ordinary bounded edge derivatives; when m≥1, (2) shows scalar links drop out, only D_e,V_i^0 enter, and coefficient norms bounded by
 C_k β J ε γ^(−m)=C_k β J ε^(1−m/4)≤C_k β J.                    (6)
For the formal locality argument it is important not to assume a uniformly bounded complex extension of the original rescaled source, because $\gamma^{-1}$ can invalidate such a bound away from the real axis. Instead group the finitely many source coordinates at each cell and take the degree-four Taylor polynomial formed from their actual real derivatives at zero, with the usual ordered coefficients and factorials. Equation (6) bounds all polynomial coefficients uniformly; the grouped local support is fixed. The resulting holomorphic polynomial family has a volume-independent complex-neighborhood norm bound. Its real derivatives through order four agree exactly with those of the physical Hamiltonian. The finite-order chain rule for the QBP map therefore identifies every required fourth-order kernel of the surrogate with the corresponding physical kernel. This establishes the required locality and Schur estimates without imposing the false complex-neighborhood assumption on the original source. The symmetry identities continue to be evaluated on the actual physical family.

All nonzero mixed derivatives have anchors contained in a single link and its endpoint or one vertex. For instance link orientation only at tail x and A_e on same link; the reverse h.c. is still local. Interactions at zero have uniform bounded finite-range norms because t,U fixed, |μ|,|t′|≤J. The augmented index set has uniform polynomial volume growth, constant multiplicity of edge/vertex anchors.

the finite-temperature Ward development Sections 2–4 quantum-belief-propagation proof applies with these local source coordinates. For completeness state the required ingredients. For Hermitian K define
 P_v=Φ_K(K_1(v)),
 Φ_K(X)=∫_{R} f(s)e^(isK) X e^(−isK) ds,
 f(s)=(2/π)log[(e^(π|s|)+1)/(e^(π|s|)−1)],
 spectral multiplier Φ(x)=tanh(x/2)/(x/2).
D e^K[X]={Φ_K(X), e^K}/2. f≥0, ∫f=1 and all time moments finite. All derivatives of P_v of total order ≤4 are finite sums of nested real-time commutator kernels anchored at the differentiated labels. Derivative slots from a single K_j may occupy different nearby augmented labels (as (6)); this only changes the constant anchor radius in the finite-temperature Ward development's proof. Real-time LR and finite exponential tails of f give connected-kernel coefficients C_I with
 ||C_I||≤C_β exp(−c_β diam I),
 and radius-r support approximants with error ≤C_β exp(−c_β r).       (7)
Uniform in ε by (6), finite derivative order and uniform local norms of K. For widely separated anchors truncate individual time-evolved local factors to r<D/(8k) neighborhoods; if all truncated supports disconnect, fully nested even commutator vanishes. Integrating short times by LR and long times by f tail gives (7). Commutator of two such kernels is again jointly connected. No imaginary-time locality or Gibbs clustering input. Constants uniform for β in compact positive intervals.

For X=K_1(G(f,g)), W constant on its combined gradient and polarization give exact
 0=D²W(G(f,g),G(fbar,g)) = <K_2(G(f,g),G(fbar,g))>+Duhamel(X†,X).
Thus 0≤Duhamel(X†,X)≤C_β ||w||₂², with w=(df,γf).
Derivation: K2 local coefficients bounded by (6); two nearby slots summed with 2|ab|≤|a|²+|b|², each bounded anchor multiplicity. Does not require separately small unrescaled orientation variance.
For P=P_{G(f,g)}, spectral multiplier satisfies <P†P>,<PP†>≤2 Duhamel(X†,X), since p_n Φ² ≤ (p_n+p_m)Φ in energy basis. Hence
 <P†P>,<PP†> ≤ C_β ||w||₂².                                      (8)
Crucial: the row currents are gradients in **both** link and orientation coordinates, so this bound remains exact even though gradients in the link coordinate alone would not be harmless for broken SU(2).

To transfer the finite-temperature Ward development's HS² estimate explicitly, take a,b,c=−iσ_(x,y,z)/2 and [a,b]=c. For arbitrary periodic complex f_i, w_i=(df_i,γ f_i), T_ab=Σ_i w_i(a) w_i(b)* on augmented labels, r_a=(Σ_b|T_ab|²)^1/2. Row field T_a· is the combined gradient of Σ_i w_i(a) f_i*; the conjugate row likewise. Thus (8) controls all row-current L² norms by C_β r_a.

Let directions v1=G(f_i,a),v2=G(f_i*,b),v3=G(f_j*,a),v4=G(f_j,b). As in the finite-temperature Ward development put M12=P_1;2+{P_2,P_1}/2 and M34=P_3;4+{P_4,P_3}/2, S_v O={P_v,O}/2. Exact unnormalized derivative identity (differentiate trace, no log partition approximation):
 D⁴W=< {M34,M12}/2−[P3,[P4,M12]]/4
        +S4 M12;3+S3 M12;4+M12;34 >.                              (9)
Sum over i,j: positive square from M34_j=M12_j†. All remaining terms have the same four types as the finite-temperature Ward development, because (9) is purely algebraic: 
 (i) all four anchors connected,
 (ii) three anchored connected and one gradient current,
 (iii) product of two cross-connected pairs,
 (iv) one cross-connected pair and two gradient currents.
They are bounded by C_β ||T||_HS² rather than (Tr T)². This follows by the same explicit sums as the finite-temperature Ward development, with edge labels replaced by augmented labels. In (i), 2|T_ab T_dc|≤|T_ab|²+|T_dc|² and sum other two coordinates against exp(−c diam), uniformly bounded. In (ii), a complete source pair contracts to T_ab, and remaining row gradient gives r_c by (8); use 2|T_ab|r_c≤|T_ab|²+r_c² and summable connected diameter. In (iii) cross factors e^(−c d(a,c))e^(−c d(b,d)) and 2ab bound give uniform sum. In (iv), middle contact O_ef between row gradients A_e,B_f has |<A_e O_ef B_f>|≤C_β e^(−c d(e,f)) r_e r_f by thermal CS. For endpoint contacts commute across one current; [O_ef,P_l] is connected kernel, its ℓ² sum against T_el bounded by C_β e^(−c′ d(e,f)) r_e, followed by CS with other row. Sum e,f using 2r_e r_f ≤ r_e²+r_f². These are precisely the only possible nonpositive remainder partitions by expansion of (9); no assumptions about disconnected correlators. Consequently
 Σ_ij D⁴W(G(f_i,a),G(f_i*,b),G(f_j*,a),G(f_j,b))
      ≥ −C_β ||T||_HS².                                         (10)

## 4. Purely physical charge response from exact Ward identity

Define R(h,k)=−D²W((h c,0),(k c,0)) (physical A only). From Duhamel positivity, local K2 and (4), R(h,h*)≤C_β||h||₂² and R(h,df)=0. For real square hoppings chemical potential and U, electron complex conjugation reverses Peierls phases, so Z(θh c,0) is even: F_c''(0)=4 R(h,h)/β. This first-derivative condition is important. In arbitrary background orbital flux and broken η, Z′ may not vanish and an extra positive term from logZ would appear. Do **not** claim (1) in that generality unless the measured field has symmetry-enforced zero mean current. Here real t,t′ suffice.

B(F) in (3) has no linear term, quadratic ½[F_x,F_y]. Fourth derivative in directions a,b,a,b vanishes by SU(2) equivariance of B itself: conjugation by π around a and b each fixes coefficient, common fixed subspace zero. This is a geometric property of B, not an assumption that the broken Hamiltonian is SU(2)-invariant. Let S(f,g)_e=(f_x g_y−g_x f_y)/2, Q=Σ_i S(f_i,f_i*). (3), chain rule and pair antisymmetries give
 D⁴W(G(f_i,a),G(f_i*,b),G(f_j*,a),G(f_j,b))
    =−R(S(f_i,f_i*), overline S(f_j,f_j*))
      +R(S(f_i,f_j), overline S(f_i,f_j)).
Only derivative on RHS is the physical link R at F=0, no orientation-source Hessian remains. The physical charge gauge identity yields R(S(f,g),S*) bounded by 
 C_β min(||f||∞²||dg||₂²,||g||∞²||df||₂²),
 using S+½d(fg)=(f_x+f_y)dg/2 and S−½d(fg)=−(g_x+g_y)df/2.
Combine (10):
 R(Q,Q*)≤C_β [||T||_HS² + Σ_ij min(||f_i||∞²||df_j||₂²,||f_j||∞²||df_i||₂²)]. (11)
Here *only* the HS matrix includes the weak mass term γ² f_i f_i*, while the pair cost uses actual gradient df. This is the central new bound.

## 5. Infrared cutoff, exact diagonal-link and transverse correction

Let n=|q|L/(2π), r0=max(1,n,ceil(γ L)), r1=floor(L/8), r_p=||p||∞. For r0≤r_p≤r1, integer momenta p with p_x>0, take
 f_(+,p)(z)=r_p^(−3/2) φ_+(z_y) exp(2π i p·z/L),
 f_(−,p)(z)=r_p^(−3/2) φ_−(z_y) exp(−2π i p·z/L),
 φ_±=(1±cos q z_y)/2.
There are O(r) momenta on shell r. For fixed displacement d from NN and diagonal links,
 ||f||∞≤r^(−3/2), ||df||₂≤C r^(−1/2)
since φ derivatives bounded C n/L≤C r/L and volume L², bounded edge count per site. The pair sum is O(1+log(L/r0)): for s≤r, use larger shell supremum r^(−3) smaller shell gradient squared s^(−1), multiplicity O(rs), then sum O(r^(−2)) over s≤r and over r. 

For HS, use U matrix with columns r_p^(1/2) w_p, w_p=(df_p,γf_p); T_group=U diag(1/r_p) U†. Let Fp be unnormalized integer plane-wave matrix on torus, ||Fp||=L. In each edge displacement block d,
 U_d=M_(φ shifted−φ) Fp diag(1/r_p) 
      + M_(φ shifted) Fp diag[(exp(±2π i p·d/L)−1)/r_p].
Each term op norm ≤C. In orientation block 
 U_F=γ M_φ Fp diag(1/r_p),
 norm ≤γ L/r0≤1. Thus ||U||≤C, HS² T_group ≤C Σ_p r_p^(−2)=O(1+log(L/r0)), both groups combined by triangle inequality. The explicit low-frequency cutoff r0 growing as γ L is essential for the orientation term; no illegal assumption of infrared convergence at fixed symmetry breaking.

The Ward field is
 Q_e=−i (g(z_y)+g(z_y+d_y))/2 Σ_(p_x>0) r_p^(−3) sin(2π p·d/L),
 g=cos q y.
Define λ=L Σ r_p^(−3) sin(2π p_x/L)≥c Σ_(r0≤r≤r1)1/r, with positive faces p_x=r and sin≥4r/L; also λ≤C harmonic sum. Symmetric p_y gives zero vertical response. When t′≠0, cannot use only NN edges as the physical field. Need exact match on diagonal links to avoid extensive residual. For every fixed displacement d, 
 e_d=λ d_x−L Σ r_p^(−3) sin(2π p·d/L)
is O(1) uniformly by sin cubic Taylor at |p|≤L/8 and p_y sign symmetry; estimate L Σ_r O(r) r^(−3) (r/L)^3=O(1). Midpoint-average profile differs from true physical line integral by factor tan(qd_y/2)/(qd_y/2)=1+O(q²); define corrected e_d using λ d_x times this factor, again uniformly O(1) since λ q² bounded. For q=0 factor1. These are exactly the e_d residuals of the finite-temperature Ward development §9, here with weak-breaking cutoff included.

For distinct nonzero displacement representatives modulo sign, functions sin(k·d) are linearly independent on open frequency boxes (finite trigonometric polynomial real analytic, Fourier coefficients independent). Choose disjoint small fixed boxes B_j in (−π/4,π/4)² away from origin whose integrated sine vectors form invertible matrix. Discrete v_(j,L)=L^(−2) Σ_(k_p∈B_j) (sin(k_p·d))_d → corresponding integral/(2π)²; uniformly invertible for L sufficiently large. Solve bounded real coefficients c_j via Σ c_j v_(j,L)=e. Add carrier pairs φ_+ e^(±ik_p·z), φ_− e^(∓ik_p·z) with squared coefficient |c_j|/L³, carrier sign chosen by c_j. Their Q adds exactly e_d/L in sine sum. Reversed links automatically antisymmetric. After correction Q=−i λ h exactly, h the physical integral on every NN and diagonal link. 

The correction's source costs remain O(1), uniformly in γ. Each group has O(L²) waves, amplitudes O(L^(−3/2)), ||df||₂,||γ f||₂≤C L^(−1/2); source matrix (unweighted columns w) op norm≤C L^(−1/2) by plane-wave orthogonality, bounded envelope and phase factors, γ≤1. Rank O(L²), hence HS² of group WW† is O(1). The correction-only pair min cost O(L⁴ · L^(−3) · L^(−1))=O(1); cross with base shell r is at most O(L² r · L^(−3) · r^(−1))=O(1/L) per shell. Finite number boxes, overlapping carrier labels legitimate as separate f labels. Thus total (11) RHS O(C_β(1+log(L/r0))). For r0≤L/32 and L large, λ comparable to log(L/r0) up to constants; dividing yields R(h,h)≤C_β/[1+log(L/r0)]. Else use R≤C_β||h||₂²=O(C_β); denominator then O(1), small L cases similarly. Since r0 comparable to L max(γ,n/L,L^-1), multiply 4/β to get (1), uniform in ε. This proves both total twist q=0 and actual nonzero-q physical Peierls response. No derivative/volume limit interchange. At finite q take L→∞ with allowed n_L/L→q/(2π), then q→0; or any sequence q_L→0.

## 6. From chemical potential to density: a finite-volume lower bound

The conversion must be uniform in volume. Strict convexity of each finite-volume pressure is not by itself sufficient. Here we give a direct finite-volume argument, in the full Fock ensemble at $t'=0$, that yields a strictly positive lower bound on the charge susceptibility throughout any compact positive-temperature interval and bounded chemical-potential interval.

Let $Q=N-L^2$ and $K=-\beta(H_0-\mu Q)$, so $[K,Q]=0$. Use the Gibbs functional $\omega(X)=\operatorname{Tr}(e^K X)/\operatorname{Tr}(e^K)$. In an energy basis $K\lvert i\rangle=k_i\lvert i\rangle$, define the odd spectral filter

$$
g(s)=e^{-s/4-s^2},\qquad
\mathcal F(a)_{ij}=g(k_j-k_i)a_{ij}.
$$

Its crucial identity is $g(-s)=e^{s/2}g(s)$, which gives, with $R=e^{K/2}$,

$$
\mathcal F(a^\dagger)R=R\mathcal F(a)^\dagger.
$$

This does not assume the odd operator commutes with the Hamiltonian. Define the Hermitian balance operator

$$
B_a=\mathcal F(a)^\dagger\mathcal F(a)
   -\mathcal F(a^\dagger)^\dagger\mathcal F(a^\dagger).
$$

It has $\omega(B_a)=0$. If $[Q,a]=q a$ ($q=\pm1$ for physical creation or annihilation), the modular identity and $[Q,K]=0$ give the exact covariance

$$
\omega(B_aQ)=-q\,\omega\big(\mathcal F(a)^\dagger\mathcal F(a)\big).
$$

To see why its right-hand side remains extensive, choose either all annihilation modes or all creation modes, whichever has bare total Gibbs mass at least half the number of modes. Such a choice exists by CAR. A uniform local bound $\|[K,a_i]\|\leq E$ controls the second moment of the transferred energy, $\sum_{mn}p_n(k_n-k_m)^2|(a_i)_{mn}|^2\leq E^2$, where $p_n=e^{k_n}/Z$. Chebyshev's inequality, with $r=2(E+1)$, gives

$$
\sum_i\omega(\mathcal F(a_i)^\dagger\mathcal F(a_i))
\geq \frac{1}{4}e^{-r/2-2r^2}M,
$$

where $M=2L^2$ is the number of spin-orbitals. The constants are small but strictly positive and independent of $L$.

It remains to bound the fluctuations of $B=\sum_i B_{a_i}$, rather than crudely bounding its operator norm by $O(M)$. The Fourier representation of $g$ is a Gaussian-weighted real-time evolution. In particular, the absolute value of the kernel is proportional to $e^{-u^2/4}$. The fermionic Lieb–Robinson inequality for physical odd operators, applied with all four creation/annihilation choices, bounds the anticommutators of the filtered modes and their adjoints by $C e^{-\eta d(i,j)}$. The time integrals are finite because every exponential moment of a Gaussian is finite. The spatial row sum is therefore uniformly bounded on the two-dimensional torus. Let $P$ bound the individual filtered-mode norms and let $S$ bound the row sum of their anticommutator norms.

The ordinary commutator of an even product with an odd operator can be expressed in terms of two anticommutators:

$$
[XY,Z]=X\{Y,Z\}-\{X,Z\}Y.
$$

Consequently the commutator of $B$ with a single filtered odd mode has a volume-independent norm bound. More importantly, the exact modular balance identity and positivity of the KMS form give

$$
\omega(B^2)\leq 8P^2SM.
$$

For the centered charge, ordinary Gibbs Cauchy–Schwarz now yields

$$
|\omega(B(Q-\omega(Q)))|^2\leq
\omega(B^2)\,\operatorname{Var}_\omega(Q).
$$

Combining the extensive covariance lower bound with the extensive balance variance upper bound gives $\operatorname{Var}_\omega(Q)\geq c L^2$ for some $c>0$, uniformly on compact temperature and chemical-potential intervals. All locality, CAR, spectral, and Gibbs identities in this argument are used in the actual finite Hubbard Fock space. No uniqueness of an infinite-volume Gibbs state, infinite-volume KMS construction, or assumed nonzero compressibility is needed.

Indeed the finite pressure $p_L(T,\mu,0)=T L^{-2}\log Z_L$ obeys

$$
\partial_\mu^2p_L=\frac{\operatorname{Var}_\omega(Q)}{TL^2}\geq\frac{c}{T_{\max}}>0.
$$

At $t'=0$, particle–hole symmetry makes $p_L$ even in centered $\mu$. Thus strong convexity yields a uniform positive secant gap between $p_L(T,\mu_0,0)$ and $p_L(T,0,0)$ for any fixed $\mu_0>0$ in the chemical-potential interval. The pressure change caused by $t'$ is bounded by $8|t'|$ per site, so for sufficiently small $|t'|$ the two secants at $\pm\mu_0$ stay separated from zero. Convexity then forces the chemical potential realizing a sufficiently small mean hole doping $\delta=-L^{-2}\omega(Q)$ to satisfy $|\mu|<\mu_0$, uniformly in $L$ and temperature on the compact interval. This is exactly the input required to transfer the microscopic near-symmetry stiffness bound to the mean-density formulation.

The remaining high-temperature region is controlled by the finite stiffness upper bound entering the conventional BKT criterion. Hence the supremum of temperatures compatible with the conventional charge-$me$ BKT criterion tends to zero as $(\delta,t')\to(0,0)$, for every fixed positive $m$ and finite onsite $U$ under the model assumptions. This argument concerns grand-canonical mean density, not a fixed-particle-number response.

## 7. Physical controls / prior work / limitations

- Classical O(3) weak easy-plane anisotropy yields a familiar logarithmically vanishing BKT temperature in effective nonlinear sigma models. Paiva et al., [*Critical temperature for the two-dimensional attractive Hubbard model*](https://doi.org/10.1103/PhysRevB.69.184501) (2004), discuss the corresponding suppression near half filling in an effective mapping. The present theorem does not claim a new inverse-logarithmic law for the physical transition temperature. Prior phenomenological expectation near η-symmetry Hubbard is not this direct microscopic inequality. the finite-temperature Ward development used the 2026 classical fourth-order Ward inequality, QBP to make it fully quantum. New ingredient here: auxiliary orientation spurions make broken-symmetry gradient blocks exact and uniformly bounded after ε^(1/4) rescaling. The finite-range Fourier correction and the finite-temperature spectral identities provide the link to actual real diagonal hopping and grand-canonical mean doping.
- Search references for actual Hubbard filling: Šimkovič et al. https://arxiv.org/html/2110.05863v1, Fig. 4 right shows density versus centered chemical potential and emerging Mott plateau at large U; T=0.2 there is not the desired T~0.03–0.08, so do not read off a low-T μ or convert δ linearly. This paper supports the caution that small δ is not necessarily small μ at practically relevant low T. No quantitative numerical exclusion of δ=1/8 follows.
- At U8 and T~0.05 the constants from QBP/LR may be enormous. Here γ=(max(|μ|,|t′|)/J)^(1/4); even symmetry breaking 0.2t for J~9t gives γ~0.386, outside the useful small-cutoff regime r0<L/32. (1) then effectively diamagnetic only. Do not sell this as a numerical phase diagram. The proof is an asymptotic open-neighborhood theorem, stronger than a single symmetry line; says no finite-T conventional superconducting dome can reach (δ,t′)=(0,0) with its T_BKT bounded away from zero.
- Extensions to other periodic lattices or finite-range real η-compatible hopping require separate geometric and gauge checks; the formalized claim here is specifically the square torus. For complex hoppings, physical R relates to F'' only when Z'(0)=0 (e.g. zero-mean nonzero-q field and exact translation symmetry, but uniform θ can have finite persistent currents). No broad complex weak-breaking claim without separate check.
- Quantitative dependence of C on β not optimized. Proving compact-β uniformity suffices for the T_BKT→0 corollary; no claimed power of log for T_BKT itself. Real-time QBP locality never assumes high-T. 
- No extension to nonlocal density W breaking η unless supplied explicit rotated term construction & source bounds; here arbitrary finite **onsite** U both signs. No fixed spin or charge sectors, no T=0, no assertion all pairing correlations must be exponential. None of the actual doped U8 numerical phases is adjudicated.

