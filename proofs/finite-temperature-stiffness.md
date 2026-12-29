# Finite-temperature charge stiffness on the half-filled Hubbard square torus

Xiangyu Ma · 29 December 2026

## 1. Main result

Consider the bipartite square torus, nearest-neighbor spin-independent hopping with arbitrary bounded complex coefficients, and the centered, positive-semidefinite, real density interaction with uniformly bounded finite spatial range and absolute row sums. Fix an inverse temperature $\beta>0$. The ensemble is either canonical $N=L^2$ including all spin sectors, or centered grand canonical ($\mu=0$ in the centered Hamiltonian).

The transverse charge probe has amplitude $L^{-1}\cos(2\pi ny/L)$ on positively oriented horizontal bonds and zero on vertical bonds. Let $D_{L,n}$ be the second derivative of $-\beta^{-1}\log Z$ with respect to the Peierls angle at zero. For any thermodynamic sequence with $n/L\to q\geq0$, followed by $q\to0$,

$$
\limsup_{q\to0}\limsup_{L\to\infty}D_{L,n}\leq0.
$$

This is a one-sided bound on the equilibrium static transverse curvature. It excludes conventional BKT superconductivity with positive charge stiffness in the stated model; it is not a proof of exponential decay of pair correlations or of absence of every kind of algebraic correlation. The precise Lean declaration is [`charge_iterated_physical`](../evidence/pr104_final_statement.txt). Its assumptions are the microscopic model and limit sequence above, not an assumed Ward identity or locality bound.

The proof below is the analytical exposition of the square-torus argument. For clarity, the broader arbitrary-geometry and direct eta-symmetry corollaries from the original research note are not included in the formalized claim. For the spin probe the intermediate logarithmic estimate is $F_s''(0)\leq C_\beta/[1+\log(L/\max(1,|n|))]$ for $|n|\leq L/16$ (equation 1), with fixed-temperature constant independent of volume. The charge comparison in §7 then gives the asserted one-sided bound.

## 2. Gauge setup, second variations

Finite torus Λ_L, volume V=L², edges E oriented once. H(A) has spinful hopping on e=(x,y) with c_x† K_xy exp(A_e)c_y + h.c. (or equivalent sign convention), A_e real su(2) anti-Hermitian matrices. Density interactions unchanged by on-site SU(2) gauge. Put K(A)=−β H(A), Z(A)=Tr_S e^{K(A)}, W(A)=Z(A)/Z(0) (W here partition ratio, distinct from charge interaction matrix). Sector S is fixed total number (all spin sectors) or full Fock; all spin-gauged Hamiltonians and local spin transformations preserve S. LR applied in full Fock, restriction cannot increase operator norm. Gauge transformation of link matrices by G_x exp(A_e) G_y^-1 leaves Z invariant. Let a,b,c=−iσ_{x,y,z}/2, [a,b]=c; ∥generators∥≤1. For fixed axes, derivative vertex form df(e)=f_y−f_x. All finite-volume derivatives evaluated at A=0, extend complex multilinearly from real anti-Hermitian axes; no complex unitary changes of variables. Derivatives K_j(A_1,...,A_j) are sums over single edges of bounded local operator coefficients (norm≤C_β) multiplied by products of edge scalar fields. Hopping phases arbitrary, interaction may be strong; derivative local.

Let X(A)=K_1(A); Duhamel symmetric sesquilinear form for operator X:
 D(X†,X)=∫_0^1 Tr(ρ^s X† ρ^{1-s} X) ds ≥0, ρ=e^K/Z.
 D²W(A,B)=<K_2(A,B)>+D(X(A),X(B)).
Abelian gauge invariance W((h+df)g)=W(hg) for g fixed and periodic f. Therefore D²W(df g,d\bar f g)=0, and
 D(X(df g)†,X(df g)) ≤ C_β ∥df∥₂².                                (2)
Define R(h,k)=−D²W(hc,kc), bilinear symmetric, not assumed PSD; R(h,\bar h)≤C_β∥h∥₂² and R(h,df)=0. Proof from Duhamel positivity + local K_2 bound, gauge invariance. At A=0 spin inversion by π-rotation about a perpendicular axis makes Z(θh c) even, so F_s''(0)=R(h,h)/β (no first derivative squared term). This remains true with orbital flux.

## 3. Exact QBP calculus and uniform spatial kernel lemma

For dimensionless Hermitian K define Φ_K(B)=∫_{R} f(t) e^{itK}B e^{-itK}dt, f(t)=(2/π) log[(e^{π|t|}+1)/(e^{π|t|}−1)]. Nonnegative integrable log singularity at 0, ∫f=1, exponential tail e^{-π|t|}, all absolute moments finite. Its spectral multiplier Φ(s)=tanh(s/2)/(s/2), 0<Φ≤1. Exact spectral differentiation of matrix exponential:
 D e^K[B]=½ {Φ_K(B),e^K}.
For direction A let P_A=Φ_{K(A0)}(∂_A K(A0)) as function of base A0 (not R response). Then unnormalized derivative rule
 ∂_A Tr(O e^K)=Tr[(∂_A O+S_A O)e^K], S_A O=½{P_A,O}.               (3)
All real derivatives Hermitian; adjoint commutes with complex conjugation of directions. At zero gradient:
 <P_{df g}†P_{df g}>, <P_{df g}P_{df g}†> ≤2 D(X†,X) ≤ C_β∥df∥₂².   (4)
In energy eigenbasis p_m=e^{k_m}/Z and x=k_m−k_n, D weight=(p_m+p_n)Φ(x)/2, unsym P norm weights p_n Φ²≤(p_m+p_n)Φ; hence factor2. No assumption of clustering.

We require up to three derivatives of P_A (at most four directions). Expand
 P_{A1;A2...Ak}=∂_{A_k}...∂_{A_2}P_{A1}
 = Σ_{e1...ek} product scalar fields A_j(e_j) × C_{g1...gk}(e1,...,ek).
**Uniform connected quasi-local kernel lemma:** for k=1..4 each operator coefficient C_I for multiset of k edge labels I satisfies
 ∥C_I∥ ≤ Cβ exp(−cβ diam I),                                     (5)
 and admits even operators supported on union of radius-r neighborhoods of these edges with error ≤Cβ exp(−cβ r). Constants independent of volume, edge labels, fixed directions g (finite axis choices). Site distance uses shortest torus metric, edge anchors equivalent up to constant.

Proof: Differentiate real-time integral for P. Derivatives of X basis K_1 are local, nonzero higher edge derivatives only when differentiated link is same edge. Derivatives of τ_t^K=e^{itK}(·)e^{-itK} via interaction-picture Dyson expansion in perturbation δK are finite sums at each k of time-ordered integrals of nested commutators among at most k real-time evolved bounded local operators, all real times |s|≤|t|. This follows from U_t=e^{it(K+δK)}e^{-itK}, ∂_t U_t=i U_t τ_t^K(δK), and conjugation; coefficient of each distinct derivative obtained by partitioning labels among δK factors and ∂K_1. Nested commutator integrals bounded by Cβ (1+|t|)^3; fixed derivative orders finite combinatorial factors, derivative under kernel dominated by exponential moments. Complex directions only multilinear extension.

Finite-range LR approximation: replace each τ_s(O_e) by even operator supported within r-neighborhood of its constant-size edge, ∥difference∥≤Cβ ∥O_e∥ exp[−μ(r−vβ|t|)] (polynomial radius factors absorbed by changing μ, velocity). This follows from restricted real-time dynamics on ball and LR Duhamel comparison of removed boundary terms; uniform for all t on finite torus. Norm of truncated time evolution≤∥O_e∥. No imaginary-time locality assumption. For error in approximating coefficient localized on union radius r, truncate every evolved factor; for |t|≤r/(2 max(vβ,1)) errors exponentially small in r, for remaining t use trivial norm and exponential tail of f times time-polynomial. Thus quasi-local support error. For diameter D, take r=floor(D/(8k)) (small D absorbed). If all factors truncated, graph of their supports by overlap is disconnected since connected path of ≤k−1 overlaps would span ≤2(k−1)(r+edge-size)<D. A fully nested commutator then vanishes: starting from innermost factor, first operator outside its support component commutes with preceding product of even operators. Local edge coincidences grouped in higher K derivatives, so union of nested-factor anchors includes all differentiated edges; if there is only one factor all edges coincide. Same split in real time gives norm ≤Cβ exp(−cβ D). This proves (5). Fixed β may be arbitrarily large: LR velocity grows with β, thus rate shrinks, but tail split never requires π>vβ. No thermodynamic limit inside derivative.

Closure: commutator of two connected kernels anchored at I,J is connected kernel at I∪J. Norm≤2∥C_I∥∥D_J∥≤Cβ exp(−cβ(diam I+diam J)); using radius d(I,J)/3 approximations and even disjoint commutativity gives also ≤Cβ exp(−c′β d(I,J)). Geometric mean of bounds, diam(I∪J)≤diam I+diam J+d(I,J) (bounded edge convention) gives exponential combined diameter. Support approximants on union via product/commutator, same uniform error. Fixed nesting order repeated finitely. Products of separate cross-contact factors need NOT be connected; handled explicitly below.

## 4. Quantum fourth derivative positive square, complete remainder table

For directions 1,2,3,4 set P_i=P_{A_i}, P_{i;j}=∂_j P_i etc; S_i as in (3). Define M12=P_{1;2}+S_2 P_1; M34=P_{3;4}+S_4 P_3. Differentiate unnormalized trace successively; exact identity
 D^4 W(A1,A2,A3,A4)=<
   ½{M34,M12}
   −¼[P_3,[P_4,M12]]
   + S_4 M12;3 + S_3 M12;4 + M12;34 >.                             (6)
Here M12;j means derivative at base field. Proof from derivative rule: after direction 1,2 result trace M12; next two yield M12;34+S4 M12;3+S3 M12;4+(∂4 S3)M12+S4 S3 M12. Algebra S4S3 M=½{S4 P3,M}−¼[P3,[P4,M]], and (∂4S3)M=½{P_{3;4},M}; gives (6). Exact unnormalized, no omitted log or connected terms.

As classical source choose f_i periodic complex, u_i=df_i, and A1=u_i a,A2=\bar u_i b,A3=\bar u_j a,A4=u_j b. Then M34=M12_j†, so sum of first term over i,j gives <(M†M+MM†)/2>≥0 for M=Σ_i M12_i.

Every remainder term can be classified by which directional positions (1,2,3,4) share a connected quasi-local kernel, or single gradient P's. Write braces for anticommutators, numerical constants universal irrelevant in norm bounds. Expansions:

- [P3,[P4,P_{1;2}]]: connected all 1234.
- [P3,[P4,{P2,P1}]] expands into {[P3,[P4,P2]],P1} (234|1), {[P4,P2],[P3,P1]} (24|13), {[P3,P2],[P4,P1]} (23|14), {P2,[P3,[P4,P1]]} (134|2).
- S4 M12;3 gives S4 P_{1;23} (123|4), S4{P_{2;3},P1}/2 (contact 23, currents 1,4), S4{P2,P_{1;3}}/2 (contact 13, currents 2,4).
- S3 M12;4 gives S3 P_{1;24} (124|3), S3{P_{2;4},P1}/2 (contact 24, currents1,3), S3{P2,P_{1;4}}/2 (contact14,currents2,3).
- M12;34 = P_{1;234} (all), {P_{2;34},P1}/2 (234|1), {P_{2;3},P_{1;4}}/2 (23|14), {P_{2;4},P_{1;3}}/2 (24|13), {P2,P_{1;34}}/2 (134|2).

This lists all terms (first double commutator includes ½ from S2). All 2-contact factors cross the two original pairs 12 and 34; all 3-contact factors contain one complete pair and one member of other. No disconnected within-original-pair terms left outside positive square.

Let T_{ef}=Σ_i u_i(e)\bar u_i(f), ρ_e=(Σ_f|T_ef|²)^1/2, t_e(l)=T_el=d(Σ_i u_i(e)\bar f_i)(l), row and conjugate exact gradients. By (4), all dressed row currents P_{t_e g} or conjugates have both left/right L²(ρ) norms ≤Cβ ρ_e. Contraction of i pairs gives T_{e1,e2}, j pairs T_{e4,e3}; orientation/conjugates only affect signs/complex conjugation; bounds use moduli.

**Class (i), all 4 connected:** norm expectation bounded by Cβ Σ_{a,b,c,d} e^{-cβ diam(a,b,c,d)}|T_ab T_dc| ≤Cβ∥T∥_HS²: 2|xy|≤|x|²+|y|², sum remaining two anchors with one fixed anchor in exponent; exponential diameter summable uniformly over bounded-polynomial-growth torus.

**Class (ii), 3-connected + current:** contract complete label pair inside kernel gives T_ab or conjugate, other label sums to row-gradient current of t_c or conjugate from third anchor c. For any order O_{abc}P_t or P_t O, thermal Cauchy bounds ≤∥O∥ Cβρ_c. Sum e^{-cβ diam(a,b,c)} |T_ab| ρ_c ≤Cβ∥T∥_HS² by 2ab and uniform anchor summation; Σρ_c²=∥T∥HS².

**Class (iii), two cross-connected pairs:** norm product ≤Cβ exp(−cβ[d(a,c)+d(b,d)]) after relabeling a,b from one original pair, c,d from other; contraction |T_ab T_dc|. 2ab then sum other pair coordinates separately, each exponential spatial sum uniformly finite. ≤Cβ∥T∥HS². Products not assumed connected.

**Class (iv), one cross-connected pair + two currents, including ENDPOINTS:** after i,j contractions, sum O_{ef} and A=P_{t_e g} (or conjugate), B=P_{t_f g′} (or conjugate). ∥O_ef∥≤Cβ e^{-cβ d(e,f)}. If contact in middle,
 |<A O B>| ≤ <AA†>^1/2 <B†O†OB>^1/2
             ≤Cβ e^{-cβ d(e,f)} ρ_eρ_f.
 For endpoint <O A B>=<A O B>+<[O,A]B>, and <A B O>=<A O B>+<A[B,O]>. By connected-kernel commutator closure with single edge current P_l,
 ∥[O_ef,P_l]∥≤Cβ exp(−cβ diam(e,f,l)).
 Consequently
 ∥[O_ef,A]∥ ≤ Σ_l |T_el| Cβ exp(−cβ diam(e,f,l))
             ≤ Cβ ρ_e exp(−c′β d(e,f)),
using ℓ² Cauchy and diam≥max(d(e,f),d(l,{e,f})); split exponent and sum over l around two anchors. Similarly B. Thermal Cauchy with remaining B or A gives same Cβ exp(−c′β d(e,f))ρ_eρ_f. Any order of A,B,O is covered by swapping A,B; nested anticommutators finite sum of these products. Sum e,f via 2ρ_eρ_f≤ρ_e²+ρ_f² and row-summable exponential. ≤Cβ∥T∥HS². This specifically avoids bounding current by ℓ¹ or using state clustering, critical at low T.

Thus exact (6) and all remainders prove
 Σ_{i,j} D^4W(u_i a,\bar u_i b,\bar u_j a,u_j b) ≥ −Cβ ∥T∥HS².       (7)
It is real (pair i,j exchange and complex conjugation). All constants from local bounded interactions, finite derivative order, QBP time moments and finite spatial exponential sums. No trace(T)² term.

## 5. Non-Abelian Ward family inequality

Same gauge geometry from classical source; verify independent of statistics. At real su2 vertex potential F_x, gauge maps link dF to B_e=log(e^{F_x}e^{F_y−F_x}e^{-F_y}), so W(dF)=W(B). BCH B=½[F_x,F_y]+O(F³), DB=0. For fa,gb mixed second derivative is S(f,g)_e c with S(f,g)=½(f_x g_y−g_x f_y). D^4B for axes a,b,a,b vanishes because conjugating by π rotation around a fixes coefficient (two b signs) and around b also fixes; fixed axes intersection zero in su2. Thus fourth chain rule (no DB terms, no DW D4B) gives
 D⁴W(u_i a,\bar u_i b,\bar u_j a,u_j b)
 =−R(S(f_i,\bar f_i), overline S(f_j,\bar f_j))
   +R(S(f_i,f_j),overline S(f_i,f_j)).
Same factors as source: pairing 13|24=0, 14|23 second has minus conjugate due antisymmetry. Set Q=Σ_i S(f_i,\bar f_i). Sum and use (7). Abelian gradient invariance of R and identities
 S(f,g)+½d(fg)=½(f_x+f_y)dg,
 S(f,g)−½d(fg)=−½(g_x+g_y)df
give R(S(f,g),overline S(f,g))≤Cβ min(∥f∥∞²∥dg∥₂²,∥g∥∞²∥df∥₂²).
Therefore quantum family bound:
 R(Q,\bar Q) ≤ Cβ[∥T∥HS²+Σ_{i,j} min(∥f_i∥∞²∥df_j∥₂²,∥f_j∥∞²∥df_i∥₂²)].     (8)
No additional nonlocal positivity assumption. This is main technical candidate.

## 6. Square torus Fourier tests for uniform AND transverse response

q=2π n/L, assume n≥0 by symmetry; 0≤n≤L/16. Let r0=max(1,n), r1=floor(L/8), r_p=∥p∥∞. Profiles g(y)=cos(q y), φ±(y)=(1±g)/2. For lattice frequencies p∈Z², r0≤r_p≤r1, p_x>0, include functions
 f_{+,p}(x,y)=r_p^-3/2 φ_+(y)e^{2πi p·x/L},
 f_{-,p}(x,y)=r_p^-3/2 φ_-(y)e^{-2πi p·x/L}.
They are periodic. On x-directed link e, their S sum Q_e=−i g(y)Σ_{p_x>0} r_p^-3 sin(2πp_x/L). On y-link the sine sum zero by p_y→−p_y symmetry (envelopes independent of p_y). Set λ=L Σ..., h_e=g(y)/L on x, 0 y, so Q=−i λ h EXACT. On faces p_x=r, 2r+1 frequencies, sin(2πr/L)≥4r/L for r≤L/8; λ≥c Σ_{r=r0}^{r1}1/r. For small L or r0/r1 near constant can use elementary upper bound Cβ∥h∥²; otherwise λ~log(L/r0).

Norms ∥f_p∥∞≤r^-3/2, ∥df_p∥₂≤C r^-1/2 because envelope derivative ≤q≤C r0/L≤C r/L, V=L². O(r) modes/shell. For s≤r select min using larger shell supremum r^-3 and smaller shell gradient² s^-1; sum pairs O(rs) ×r^-3 s^-1=C/r², summing s=r0...r yields C/r; thus total O(1+log(L/r0)).

T HS bound: in each of two groups U columns r_p^{1/2} df_p, T_group=U diag(1/r)U†. For oriented edge direction j,
 U_j=M_{Δ_jφ} F diag(1/r)+M_{φ shifted}F diag[(e^{±2πip_j/L}−1)/r],
where F unnormalized plane waves on L² cells, ∥F∥=L. ∥Δφ∥∞≤C r0/L, hence first term norm ≤C; second diagonal≤C/L, so ∥U∥≤C. T_group HS²≤C Σ_p r^-2≤C(1+log(L/r0)), combine groups. This is source-style Fourier bound but exact torus field and low-frequency cutoff different. Apply (8), R(−iλh,iλh)=λ²R(h,h), obtain (1), including n=0 (g=1, φ−=0). No thermodynamic limit until after Hessian computed at each finite system.

At fixed q nonzero small use allowed q_L=2πn_L/L→q, estimate uniform as L→∞; after q→0 bound vanishes. Also along every allowed q_L→0 sequence. h=cos/L, so F curvature in θ equals volume-normalized curvature for bare local field a cos(qy), a=θ/L. This is static transverse coefficient with mean cos²→1/2 for generic q; conventional normalization may multiply 2, irrelevant to vanishing upper. Uniform h=1/L gives total angle twist, d=2 no additional power of L. Twist amplitude derivative first, standard equilibrium stiffness, separate from real-frequency Drude.

## 7. Half-filled charge-versus-spin partition comparison (any link profile)

Consider same centered Hubbard with up hopping K^+ and down K^- both Hermitian opposite-sublattice edge support, not necessarily equal. PH down h_i=η_i c_i↓† with bipartite η_i=±1, same matrix coefficient map C as the zero-temperature development:
 u_i→Π a_i C, u_i†→a_i†Π C, h_i→Π C a_i†, h_i†→Π C a_i.
Then H matrix superoperator ℒ_{+,-}(C)=T_+ C + C T_- −Σ W_ij N_i C N_j, T_± Hermitian spinless one-body K^± plus ½Σ W N_iN_j, other equal constants. On bipartite edge −η_iη_j=1 so down PH **right transpose gives original K^- coefficient, not its conjugate**. Density shift n_i−1=N_i C−C N_i. W≥0 factor W=B^TB, Mα=Σ Bαi N_i Hermitian. Cross CP superoperator ∑ Mα C Mα. T± and Mα conserve spinless number.

Use convergent finite-dimensional Dyson expansion of e^{−βℒ_{+,-}} in cross term, each path γ (jump labels/times) with positive counting/Lebesgue weight gives map C→L_+(γ) C L_-(γ)†, same placement of Hermitian e^{-sT±} and Mα factors on both amplitude sides. Canonical N_phys=V translates to C blocks with equal spinless particle numbers: projection C→Σ_n P_n C P_n. Trace on HS canonical subspace therefore
 Z(K^+,K^−)=∫dγ Σ_n Tr(P_n L_+(γ)) overline{Tr(P_n L_-(γ))}.
GC centered similarly without projectors, single full trace (not independent block sum; full Fock supertrace). Cauchy-Schwarz in (γ,n) or γ yields
 Z(K^+,K^−)≤√[Z(K^+,K^+) Z(K^−,K^−)]                         (9)
since physical partition Z positive real, norm square endpoints exactly their partition functions. No sign problem assumption or real hopping assumption. W SPD not needed for this inequality, PSD sufficient. In canonical fixed spin imbalance only one equal block possible, but spin Ward requires all S_z; use full half-filled N ensemble.

Let K^±=K exp(±iθ h_e) electron link phases for arbitrary real h. Spin SU2 angle −2θ along c=−iσ_z/2 gives physical up +θ and down −θ. Denote F_s in angle variable, F_c in electron θ variable. (9), F=−T logZ, gives
 F_s(−2θ)≥½[F_c(θ)+F_c(−θ)].
At θ=0 exact equality; smooth finite-size function difference nonnegative, Hessian ≥0:
 F_c''(0)≤4 F_s''(0).                                         (10)
Works arbitrary nonuniform link phases h, even with background complex orbital flux; no need F_c even (F_s even from spin rotation). Then combine §6. Nothing about canonical doping N≠V: unequal spinless blocks not same trace endpoint; comparing to magnetized half gives extensive nonzero free-energy gap so derivative inference fails. Real same-sublattice hopping also invalid PH right match.

