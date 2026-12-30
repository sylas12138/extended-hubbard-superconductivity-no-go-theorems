# Unrestricted two-electron order

Theorem 1 in the [paper](../paper/hubbard.pdf) concerns the full two-particle density matrix. In the repository the singlet and triplet estimates are Theorems 1 and 4. Appendices C and D give the short-pair estimate and the extension to all separations. Appendix I records differences between the paper and Lean.

For every sequence of admissible graphs with volume tending to infinity,

$$
\lim_{V\to\infty}\sup_{\psi}\frac{\lambda_{\max}(\Gamma^{(2)}_\psi)}{V}=0.
$$

The supremum is over the full set of normalized half-filled canonical ground vectors. We keep fixed the maximum degree, interaction range, hopping bounds and charge-interaction bounds, including a strictly positive lower bound for the charge matrix. The graph is connected and bipartite. Both spins have the same Hermitian hopping supported on graph edges. No charge gap or symmetry of a chosen ground vector is assumed.

## Where the fixed distance enters

The [fixed-range argument](dressed-and-triplet.md) rules out a strong local triplet mean on long segments even in normalized trial states of sufficiently small total excess energy. A state with this mean may superpose different particle numbers. The required segment length and allowed excitation energy can depend on the chosen range. Taking a growing cutoff in this estimate alone would not control the unrestricted matrix.

## Proof map

1. [Separate the far weight](../NoGo/TripletEscape.lean). A macroscopic eigenvalue would give a common final vector with extensive squared transition weight. The contribution from any preassigned cutoff is subextensive. [Select a segment](../NoGo/TripletWindow.lean) and [orthogonalize exterior partners](../NoGo/TripletPartners.lean) by a rectangular polar decomposition. This gives commuting anchor pairs with a large mean acting on the ground state.
2. [Compare nested segments](../NoGo/TripletDescent.lean). Unless a smaller segment has a definite increase in squared mean norm, a correlated square survives after [deleting the buffer](../NoGo/TripletTrim.lean). The denominator of the large mean is unchanged. A [finite list of lengths](../NoGo/TripletScales.lean) rules out repeated increases.
3. [Match the endpoints](../NoGo/TripletReflection.lean) with one common reflection in each short segment. [Exterior observables commute](../NoGo/TripletRemoteTest.lean), including the two orientations of the same edge. The [joint effects](../NoGo/TripletMeasure.lean) then reveal a nonzero equal-spin signal with a probability bounded below independently of the graph volume.
4. [Finite propagation](../NoGo/TripletLR.lean) controls the commutators with the exterior. [A positive spectral filter](../NoGo/TripletSpectralFilter.lean) retains the signal because the excitation spectrum is one-sided. A [shifted square root](../NoGo/TripletAmplify.lean) gives a low-energy vector. The [buffered trial](../NoGo/TripletBuffered.lean) contradicts the short-pair estimate. [All scales](../NoGo/TripletCutFilter.lean) are fixed before the volume. [The final theorem](../NoGo/TripletUnrestricted.lean) discharges the intermediate transfer conditions.
5. [Combine the spin channels](../NoGo/TripletFull.lean). For any common final vector the squared transition norm in the ordered spin-orbital basis equals twice the singlet weight in the paper’s convention plus the triplet weight. The factor two comes from the singlet normalization. Taking the supremum bounds the full eigenvalue even for a nonzero singlet–triplet cross block.

## Exact declarations

[Triplet limit](../evidence/replay-unrestricted/targets.txt#L842) · [finite-volume full bound](../evidence/replay-unrestricted/targets.txt#L867) · [quadratic form for any complex pair orbital](../evidence/replay-unrestricted/targets.txt#L881) · [full limit](../evidence/replay-unrestricted/targets.txt#L897)

The order of quantifiers allows the entire pair wavefunction to depend on volume. The conclusion does not determine the charge gap, address doping or extend to unrestricted four-particle density matrices.
