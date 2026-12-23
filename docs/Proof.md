# Mathematical Proof Guide

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Finite certificates](Certificates.md) ·
[Module index](Modules.md) · [Verification](Verification.md)

This document provides a self-contained mathematical roadmap for the eleven
public theorems assembled in [`Solution.lean`](../Solution.lean) and specified
independently in [`Challenge.lean`](../Challenge.lean). On the proof side, the
model definitions start from [`QXY/Model.lean`](../QXY/Model.lean), matching
`Challenge.lean` declaration for declaration. Intermediate modules isolate
analytical hypotheses cleanly, and every hypothesis is discharged before the
public theorems are assembled.

| Main question | Assembly module | Key inputs |
| --- | --- | --- |
| Why every spin has no third phase | [Massless](../QXY/Massless.lean) | [Massive](../QXY/Massive.lean), [Stiffness](../QXY/Stiffness.lean), [Axis](../QXY/Axis.lean) |
| Why $S \ge 196$ enters the algebraic phase | [Spin196](../QXY/Spin196.lean) | [FrameLimit](../QXY/FrameLimit.lean), [SparseCost](../QXY/SparseCost.lean), [ThresholdMeter](../QXY/ThresholdMeter.lean) |
| Why ceiling removal recovers the full Fock trace | [FockTwist](../QXY/FockTwist.lean) | [RealSectors](../QXY/RealSectors.lean), [DominateAngle](../QXY/DominateAngle.lean) |
| Why the fixed Bose–Hubbard model has both phases | [BoseTransition](../QXY/BoseTransition.lean) | [BoseRegions](../QXY/BoseRegions.lean), [BoseCenter](../QXY/BoseCenter.lean) |

## 1. Finite-volume positivity, twist derivatives, and winding

[Geometry](../QXY/Geometry.lean) and [Ladder](../QXY/Ladder.lean) establish
that nearest-neighbor bonds on $\Lambda_L = (\mathbb{Z} / L\mathbb{Z})^2$ ($L = n + 4 \ge 4$)
are simple and unrepeated, that spin operators on distinct sites commute, and
that raising and lowering operators for spin $S = (m + 1)/2$ act with the
standard matrix elements $\sqrt{(q + 1)(2S - q)}$. [Casimir](../QXY/Casimir.lean) and
[Statements](../QXY/Statements.lean) verify the $\mathfrak{su}(2)$ commutation
relations and quadratic Casimir value $S(S + 1)$ including the extremal states
$q = 0$ and $q = 2S$. Reversing the orientation of a seam-crossing arc
conjugates the Peierls phase $e^{i\theta\thinspace\mathrm{cross}}$, so the twisted
Hamiltonian is Hermitian; [Twist](../QXY/Twist.lean) proves reality and strict
positivity of the twisted partition trace $Z_L(\theta)$.

Set $A = S + 1/2$. Expanding $e^{-\beta H}$ into finite ordered sequences
(words) $w$ of directed hopping operators assigns to each word a nonnegative
weight proportional to $(\beta J)^{|w|} / |w|!$ times the trace of the ordered
operator product, and twisting across a seam along axis $i$ simply multiplies
that weight by $e^{i\theta W_i(w)}$, where $W_i(w)$ is the net signed seam
winding of $w$. [Words](../QXY/Words.lean) and [Fourier](../QXY/Fourier.lean)
organize this expansion by word length, and [Moments](../QXY/Moments.lean) uses
$|W_i(w)| \le |w|$ to dominate the first and second $\theta$-derivatives term by
term using the series at coupling $4\beta J$. [AngleLaw](../QXY/AngleLaw.lean)
and [Variance](../QXY/Variance.lean) establish true differentiability of
$\log Z_L(\theta)$ at $\theta = 0$ and the winding-moment identities for
$U_L = -\partial_\theta^2 \log Z_L(\theta)\big\vert_{\theta = 0}$ and
$D_L = 1 - Z_L(\pi/2) / Z_L(0)$:

$$
U_L = \mathbb{E}[W_i^2],
\qquad
D_L = \mathbb{E}\bigl[1 - \cos(\pi W_i / 2)\bigr] \le U_L.
$$

Single-particle paths in [Particle](../QXY/Particle.lean) prove
$G_L(x) = \langle S_0^+ S_x^- \rangle_{\beta, L} > 0$ and $D_L > 0$. Isolating
a single non-contractible coordinate row and summing over all $L!$ temporal
orderings of the $L$ hops around the cycle cancels the $1/L!$ Taylor factor;
[`D_floor`](../QXY/RowFloor.lean#L59) (using [Cut](../QXY/Cut.lean) and
[RowFloor](../QXY/RowFloor.lean)) yields

$$
D_L \ge \exp\left[-L\left(8 \beta J A^2 - \log\frac{\beta J}{m + 2}\right)\right].
$$

This bounds the even-period supremum $\mu$ in [Mass](../QXY/Mass.lean) above,
while $D_L < 1$ along arbitrarily large even periods implies $\mu \ge 0$.
[Threshold](../QXY/Threshold.lean) isolates the unique root
$\alpha \in (7/40, 9/50)$ of $[2(1 - \alpha)^2 - 1]^2 = \alpha(1 - \alpha)^2$,
and [Open](../QXY/Open.lean) deduces openness of $\lbrace\beta > 0 : \mu > 0\rbrace$ from
the continuity of finite-volume $D_N$ in $\beta$ and the strict single-box
characterization $\mu > 0 \iff \exists k,\thinspace D_{2k+4} < \alpha$.

## 2. All-temperature power-law upper bounds and the high-temperature region

For a finite matrix alphabet closed under transpose, reflecting a trace-maximizing
word of even length $2k$ reduces its trace to an iterated symmetric product
$(B B^\top)^k$. [TraceBoard](../QXY/TraceBoard.lean) and
[SymmetricPart](../QXY/SymmetricPart.lean) combine this reflection bound with
the finite-dimensional Lie product limit in
[ProductLimit](../QXY/ProductLimit.lean) to dominate matrix-exponential traces
by their symmetric parts.

Applying a real diagonal gauge transformation weighted by site occupations in
[Gauge](../QXY/Gauge.lean) shows that for any real test function $f$ on
$\Lambda_L$ whose discrete gradient satisfies $|\nabla_a f| \le 1$ on every
directed arc $a$,

$$
G_L(x) \le A^2 \exp\left[\beta J A^2 \sum_{a \in \mathrm{Arc}} (\nabla_a f)^2 - f(x) + f(0)\right].
$$

In [Radial](../QXY/Radial.lean), a truncated concentric-shell trial function
using the harmonic sum $H_R = \sum_{0 \le k < R} (2k + 1)^{-1}$ achieves height
drop $t H_R$ with directed gradient energy at most $8 t^2 H_R$. Optimizing $t$
in [Power](../QXY/Power.lean) produces an algebraic upper bound in the periodic
$\ell^\infty$ distance $R(x) = \max(\mathrm{rad}(x_1), \mathrm{rad}(x_2))$
with exponent $1 / [64(1 + \beta J A^2)]$; combining this with
$1 + d(x) \le (1 + R(x))^2$ for the periodic $\ell^1$ graph distance
$d(x) = \mathrm{rad}(x_1) + \mathrm{rad}(x_2)$ yields the published
graph-distance exponent $1 / [128(1 + \beta J A^2)]$. Splitting
the spatial average $O_L = L^{-2} \sum_x G_L(x)$ into a fixed box around the
origin (diluted by $L^{-2}$) and the exterior (controlled by the power-law
upper bound) proves $O_L \to 0$ at every fixed positive temperature.

In the high-temperature regime, [Trail](../QXY/Trail.lean),
[WindTrail](../QXY/WindTrail.lean), and [Codes](../QXY/Codes.lean) extract a
directed path of length at least $R(x)$ supporting an off-diagonal two-point
insertion and a directed circuit of length at least $L$ supporting a nonzero
winding. [Witness](../QXY/Witness.lean) bounds the sum of all words containing
a prescribed subword, and [High](../QXY/High.lean) shows that
$\beta J A^2 \le 1/32$ secures a factor of $1/2$ per step, giving
$G_L(x) \le 2 A^2 \cdot 2^{-R(x)}$ and $U_L \le 16 L^2 \cdot 2^{-L}$ on all
periods $L \ge 4$.

## 3. Double cover, spatial transfer, and exact even-period rates

### Two-replica traces and double-cover inequalities

Overlaying two identical copies of a spin $S$ system,
[TraceReduction](../QXY/TraceReduction.lean) uses the $\mathfrak{su}(2)$
commutation relations and trace cyclicity to reduce arbitrary two-replica word
identities to diagonal words. In [SymDifference](../QXY/SymDifference.lean),
`spin_trace_identity` expresses the physical two-replica local trace as the
difference between the degree $(m + 1)$ and degree $(m - 1)$ symmetric-power
traces on $\mathbb{C}^4$ (with only the leading term when $m = 0$).

[LocalCone](../QXY/LocalCone.lean) and [BellSigns](../QXY/BellSigns.lean)
establish positivity of the resulting local traces in both the mixed basis
(preserving a common twist) and the planar Cartesian basis (used later for
four-point inequalities). [WordCone](../QXY/WordCone.lean) extends this
positivity across sites, sums, products, and matrix exponentials, and
[CoverBounds](../QXY/CoverBounds.lean) compares the partition function of a
two-sheeted cover crossing an arbitrary subset of bonds against two decoupled
copies.

### Two doubling inequalities

Let $P_L$ denote `doubleRatio` in [RatioProduct](../QXY/RatioProduct.lean): the
product of the partition-function ratios from an $L \times L$ square to a
$2L \times L$ rectangle and from that rectangle to a $2L \times 2L$ square.
Whenever $D_L \le d \le 1/4$, the double-cover bounds give

$$
(1 - d)^2 P_L \ge \bigl[2(1 - d)^2 - 1\bigr]^2.
$$

* **All-period stiffness floor.** Comparing curvatures under angle doubling in
  [Stiffness](../QXY/Stiffness.lean) yields $P_L U_{2L} \le U_L$ for every
  integer $L \ge 4$ (odd or even). If $\mu = 0$, then every even box satisfies
  $U_{2L} \ge D_{2L} \ge \alpha$; assuming $U_L \le 2/25$ would force
  $D_L \le 2/25$, hence $P_L \ge 1/2$ and $U_L \ge \alpha / 2 > 2/25$, a
  contradiction. Thus $U_L > 2/25$ for every $L \ge 4$.
* **Sharp even-period deficit doubling.** For even periods,
  [Doubling](../QXY/Doubling.lean) establishes $P_L D_{2L} \le D_L^2$. Whenever
  $D_L \le \alpha$, the defining equation of $\alpha$ yields $P_L \ge \alpha$,
  so $D_{2L} / \alpha \le (D_L / \alpha)^2$. Thus any exponential decay rate
  observed in a single even box is preserved under repeated doubling.

The sharp deficit doubling requires spatial transfer matrices.
[Contraction](../QXY/Contraction.lean) exchanges space and imaginary time on a
finite time grid, [TransferStar](../QXY/TransferStar.lean) proves self-adjoint
transfer reflection and flux selection rules, and
[FluxTrace](../QXY/FluxTrace.lean) together with [Sector](../QXY/Sector.lean)
uses positivity of even-power flux-sector weights before returning to the
continuous-time matrix exponential via the Lie product limit.

### Exponential phase and exact rates

Whenever $0 < r < \mu$, [Dyadic](../QXY/Dyadic.lean) selects a doubled even
scale with decay rate strictly above $r$, and
[Interpolate](../QXY/Interpolate.lean) together with [Scale](../QXY/Scale.lean)
interpolates from short even cylinders to arbitrary target squares (including
odd side lengths). [PairDecay](../QXY/PairDecay.lean) uses the nonzero flux
forced between separated insertions to bound $G_L(x)$, while
[AngleDecay](../QXY/AngleDecay.lean) bounds the decay of $1 - Z_L(\theta)/Z_L(0)$
uniformly in $\theta$. Combining a real seam tilt for large windings with small
angles yields the $L^2 e^{-rL}$ curvature bound in
[CurvatureDecay](../QXY/CurvatureDecay.lean).

[Massive](../QXY/Massive.lean) absorbs the remaining finitely many small boxes
into a constant $C_r$. On even periods, matching the lower bound
$\alpha e^{-\mu L} \le D_L \le U_L$ against the exponential upper bounds for
every $0 < r < \mu$ yields the exact even-period logarithmic limits of both
$D_L$ and $U_L$; when $\mu = 0$, the same lower bound combined with the
volume-uniform upper bound on $U_L$ from
[MomentBound](../QXY/MomentBound.lean) forces both rates to vanish.

## 4. From uniform stiffness to pointwise algebraic lower bounds

In [FourPoint](../QXY/FourPoint.lean), `two_currents` proves that if all four
two-time planar spin correlations across two bonds are bounded by $M$, then the
normalized two-time current correlation between those bonds has magnitude at
most $M^2$. [TimeCompare](../QXY/TimeCompare.lean) bounds arbitrary two-time
correlations by a volume-independent multiple of the equal-time correlation at
the same spatial displacement, and [`ward`](../QXY/Response.lean#L57) in
[Response](../QXY/Response.lean) expresses commutators with local spin
rotations as thermal boundary responses.

1. [TwoCuts](../QXY/TwoCuts.lean) and [Far](../QXY/Far.lean) place two
   separated spatial cuts to convert an upper bound on long-distance
   correlations into an upper bound on the stiffness $U_L$.
2. [`far_step`](../QXY/ShellWard.lean#L74) in [ShellWard](../QXY/ShellWard.lean)
   bounds the cost of crossing one square shell by the shell perimeter times
   the maximum correlation on that shell. Iterating across shells and comparing
   against $U_L \ge 2/25$ proves in [ShellHit](../QXY/ShellHit.lean) that every
   admissible shell $k \le R \le k + 1$ contains a site where $G_L(x)$ exceeds
   a positive constant multiple of $(k + 1)^{-2}$.
3. [Axis](../QXY/Axis.lean) reflects a shell witness across a coordinate axis
   and bridges short axial shifts using volume-independent neighbor floors to
   obtain exponent $4$ along each axis; [Massless](../QXY/Massless.lean) joins
   the two coordinate axes to obtain the pointwise bound
   $G_L(x) \ge c (1 + R(x))^{-8}$ with explicit positive coefficient
   `powerFloor`.

Together with Section 3, this completes the all-spin dichotomy for every fixed
spin $S \ge 1/2$ and every $\beta > 0$, with neither temperature monotonicity
nor any lower bound on $S$.

## 5. Short imaginary-time slabs and low-temperature existence

For any fixed $(S, J, \beta)$, showing that $U_L \ge \delta > 0$ along
arbitrarily large even periods in a single coordinate direction suffices to
place $(S, J, \beta)$ in the algebraic phase: if $\mu > 0$, then Section 3
would force $U_L \to 0$. Once $\mu = 0$, the dichotomy automatically upgrades
any small $\delta > 0$ to the full algebraic phase—including $U_L > 2/25$ and
both-sided power-law bounds on **all** odd and even periods $L \ge 4$ and in
both directions.

The first existence proof, `large_spin` in [Low](../QXY/Low.lean), extracts a
short imaginary-time slab and expands it into timed hop schedules via
[ClockLimit](../QXY/ClockLimit.lean). On each bond, the net difference of
directed hop counts defines an integer current whose divergence is fixed by the
slab's boundary occupations, while the exterior thermal trace contributes an
arbitrary additive winding offset. [Release](../QXY/Release.lean) and
[PhaseGame](../QXY/PhaseGame.lean) shift currents by discrete curls of
height functions—preserving divergence everywhere and remaining flat across
blocked bonds—while [Survival](../QXY/Survival.lean) and
[PaintWind](../QXY/PaintWind.lean) bound the probability of nonzero total
winding uniformly over all exterior offsets. Outside the slab,
[TimeSlab](../QXY/TimeSlab.lean) and [PolarRatio](../QXY/PolarRatio.lean)
control the exterior pressure, closing the existential large-spin bound.

[MarkedRay](../QXY/MarkedRay.lean) refines this scheme using the two-width
Poisson certificates of [TwoWidths](../QXY/TwoWidths.lean), endpoint marking,
and five certified magnetization intervals. Combined with `Cooling` in
[Settle](../QXY/Settle.lean) and [MiddleMeter](../QXY/MiddleMeter.lean), this
establishes the low-temperature half-lines $S \ge 500, \beta J \ge 8/5$ and
$S \ge 700, \beta J \ge 1$.

## 6. Cost comparison and low-temperature half-line for spin 196

The assembly theorem [`cofinal_winding`](../QXY/Spin196.lean#L40) in
[Spin196](../QXY/Spin196.lean) assumes $A = S + 1/2 \ge 393/2$ and
$\beta J \ge 13$, and isolates a short slab of length $a = 6.1 / A^2$ leaving
exterior duration $\beta J - a \ge 999 a$.

### Simultaneous control of endpoints and hopping words

Combining two-time trace convexity ([HeatPair](../QXY/HeatPair.lean)) with the
coherent-state pressure gain ([PinPressure](../QXY/PinPressure.lean)),
[TiltBound](../QXY/TiltBound.lean) bounds exponential moments on any
independent set $I \subset \Lambda_L$ (a vertex set containing no
nearest-neighbor pair). Writing $z = (S^z)^2 / A$ and defining the clipped
magnetometer reading

$$
s(z) = \min\bigl\lbrace 0.95 z - 1.1 - \log(1 + 0.6 z),\thinspace 41\bigr\rbrace,
$$

[Magnetometer](../QXY/Magnetometer.lean), [Saturate](../QXY/Saturate.lean),
and [ThresholdMeter](../QXY/ThresholdMeter.lean) prove that
$\langle \exp(\sum_{x \in I} s(z_x)) \rangle \le 1$ for every independent set
$I$.

[JointMoment](../QXY/JointMoment.lean) and [Tariff](../QXY/Tariff.lean) couple
this endpoint meter with exponential tilts of directed hop counts inside the
slab. [AverageRemoval](../QXY/AverageRemoval.lean) averages the weight change
under deleting a pair of hops, [OrderedBox](../QXY/OrderedBox.lean) and
[MomentWindow](../QXY/MomentWindow.lean) expand logarithmic spin amplitudes
around the midpoint magnetization, and [DegreeStep](../QXY/DegreeStep.lean)
performs degree-by-degree positive inversion handling both jump signs
simultaneously. [CompleteRange](../QXY/CompleteRange.lean) certifies the full
normalized midpoint band $|c_{\mathrm{mid}}| \le 31/100$ by joining seventeen
rational tables (detailed in [docs/Certificates.md](Certificates.md)).

[ShareSplit](../QXY/ShareSplit.lean) allocates endpoint marks fairly across
incident stars, [LocalPayment](../QXY/LocalPayment.lean) converts discarded
fractions into local functions of physical words and boundary spins, and
[SparseCost](../QXY/SparseCost.lean) bounds the normalized probability that
every vertex of a prescribed independent set $I$ fails by

$$
(25.5 \times 10^{-6})^{|I|},
$$

without assuming spatial independence across sites.

### Defect budget and annular repair

[LocalRepair](../QXY/LocalRepair.lean) and
[LocalOperator](../QXY/LocalOperator.lean) construct linear height corrections
supported inside concentric square annuli, leaving outer boundary values
unchanged while controlling gradient norms and Dirichlet energy.
[Multiscale](../QXY/Multiscale.lean) regroups nearby defects onto midpoints
and iterates across scales, using finite-scale certificates in
[SquareRows1](../QXY/SquareRows1.lean)–[SquareRows6](../QXY/SquareRows6.lean)
and inductive tail bounds in [TailStage](../QXY/TailStage.lean).

On even tori, checkerboard partitioning together with
[DimerMatch](../QXY/DimerMatch.lean) and [CoverPrize](../QXY/CoverPrize.lean)
reduces arbitrary defect sets (including adjacent defects) to independent-set
bounds. `combined_law` in [InitialLaw](../QXY/InitialLaw.lean) budgets up to
$46 \times 10^{-6}$ including the initial scale cost; after subtracting the
$20 \times 10^{-6}$ launch price ([FilmPrice](../QXY/FilmPrice.lean)),
[FilmTerms](../QXY/FilmTerms.lean) and [FilmWin](../QXY/FilmWin.lean) permit
local failure costs up to $26 \times 10^{-6}$. The strict gap $25.5 < 26$
survives the continuous-time limit.

### Returning to physical winding and placing transition endpoints

[ProfileWind](../QXY/ProfileWind.lean) controls single-bond currents via a
certified sixty-term discrete Gaussian mixture
([FilmControl](../QXY/FilmControl.lean),
[FilmInfinite](../QXY/FilmInfinite.lean)), while
[ClockControl](../QXY/ClockControl.lean) and
[ScreenSeries](../QXY/ScreenSeries.lean) incorporate timestamp-discrepancy
screens. [WeaveWind](../QXY/WeaveWind.lean) conditions on the three marked
streams to extract a positive winding lower bound,
[GridReturn](../QXY/GridReturn.lean) sums back over marks, and
[FrameLimit](../QXY/FrameLimit.lean) removes the auxiliary time grid, yielding
$U_L \ge e^{-18 \cdot 0.58} / 4$ on arbitrarily large even tori. By Section 5,
this places the entire ray $\beta J \ge 13$ in `criticalPhase`. Finally,
[Endpoints](../QXY/Endpoints.lean) and [Transition](../QXY/Transition.lean)
combine openness of the exponential phase with the dichotomy to construct
$0 < u \le v < \infty$ at fixed $(m, J)$.

## 7. Untruncated full-Fock Bose–Hubbard traces and derivatives

For the soft-core Bose–Hubbard Hamiltonian with quadratic well $(n_x - \nu)^2$,
removing local occupation ceilings $m + 1 \to \infty$ at fixed $(L, \nu, \beta)$
and identifying the limits with canonical sector sums proceeds in four steps:

1. **Ceiling-uniform bounds.** [DensityBound](../QXY/DensityBound.lean) and
   [Population](../QXY/Population.lean) bound local hopping contributions
   against the quadratic well using the largest mean occupation at the
   ceiling-independent scale $B = 10^8 + \nu + \beta^{-1/2}$.
   [VolumeCap](../QXY/VolumeCap.lean) deduces finite-box upper bounds on the
   partition function and correlation numerator independent of $m$.
2. **Positive word coupling.** [Alphabet](../QXY/Alphabet.lean) and
   [PageLaw](../QXY/PageLaw.lean) add a common scalar shift to diagonal entries
   to form nonnegative word alphabets. Coupling two ceilings with the same
   shift in [Growth](../QXY/Growth.lean) and
   [FullTrace](../QXY/FullTrace.lean) proves monotone convergence of both the
   partition function and the correlation numerator as $m \to \infty$.
3. **Twist differentiability.** To control complex phases,
   [FourMore](../QXY/FourMore.lean) and [Dominate](../QXY/Dominate.lean)
   dominate the angular increments and first two $\theta$-derivatives by the
   increments of the partition function with fourfold hopping. Via
   [Increments](../QXY/Increments.lean),
   [GrandResponse](../QXY/GrandResponse.lean) proves differentiability of
   $\log Z_L(\theta)$ after ceiling removal and convergence of the truncated
   curvatures $-Z_{L,m}''(0)/Z_{L,m}(0)$ to $U_L$.
4. **Canonical sector summation.** [Sectors](../QXY/Sectors.lean) and
   [FockMove](../QXY/FockMove.lean) verify that every natural occupation
   configuration enters a unique $k$-particle sector `Sector n k` (where every
   local occupation is automatically at most $k$) with exact bosonic hopping
   amplitudes. [NumberBlock](../QXY/NumberBlock.lean) and
   [BlockHeat](../QXY/BlockHeat.lean) establish particle-number conservation
   and exact stabilization of each $k$-sector matrix exponential once $m \ge k$.
   [RealSectors](../QXY/RealSectors.lean) sums the untwisted trace and
   correlation numerator over all $k \in \mathbb{N}$, while the entrywise
   diamagnetic bound in [DominateAngle](../QXY/DominateAngle.lean) yields
   absolute convergence of the complex twisted trace in
   [FockTwist](../QXY/FockTwist.lean).

[BoseParticle](../QXY/BoseParticle.lean) retains the strictly positive
contributions already realized at ceiling $m = 1$ to prove $G_L(x) > 0$ and
$U_L > 0$ in every finite box.

## 8. High- and low-temperature regimes for the fixed Bose–Hubbard model

In [HighBose](../QXY/HighBose.lean), the condition $16 \beta B \le 1/32$
produces exponential decay across all periods, and
[BoseRegions](../QXY/BoseRegions.lean) derives it from the explicit sufficient
condition $0 < \beta \le 1 / [1024(10^8 + \nu)]$.
[GaugeBose](../QXY/GaugeBose.lean) and [PowerBose](../QXY/PowerBose.lean)
extend the real gauge argument to the untruncated Fock space, proving the
all-temperature upper bound with $C = \beta^{-1} e^{16\beta B}$ and
$\eta = 1 / [64(1 + 16\beta B)]$, together with $O_L \to 0$.

On the low-temperature side, both the two-point correlation and the winding
stiffness are bounded directly on every period $L \ge 4$ (odd and even).
[SourcePath](../QXY/SourcePath.lean) constructs an integer dipole current of
divergence $\delta_0 - \delta_x$ with logarithmic energy, and
[UnitFlux](../QXY/UnitFlux.lean) constructs a unit-winding trial current of
squared energy $1$ in either direction, comparing both signs to handle an
arbitrary exterior winding.

[MixedLayer](../QXY/MixedLayer.lean) and [Filling](../QXY/Filling.lean) fix the
slab clock parameters before selecting $\nu$,
[WellTube](../QXY/WellTube.lean) controls the integrated well variation along
a trajectory tube, [SlabTails](../QXY/SlabTails.lean) assigns exceptional
events to either hopping counts or local residence times, and
[ThermalBoost](../QXY/ThermalBoost.lean) together with
[Reservoir](../QXY/Reservoir.lean) bounds the exterior thermal trace.
[SlabRegular](../QXY/SlabRegular.lean) verifies the clock-law hypotheses for
every $\beta \ge 1$ and $m \ge 2\nu$ at sufficiently fine time mesh. Removing
the grid in [GridAccess](../QXY/GridAccess.lean) (`all_pair` and `all_wind`)
and recombining the two time intervals in [SlabTurns](../QXY/SlabTurns.lean)
and [JoinedSlab](../QXY/JoinedSlab.lean) passes to the untruncated Fock space
in [ColdGreen](../QXY/ColdGreen.lean) and [ColdStiff](../QXY/ColdStiff.lean):
with $\kappa = 2^{-520} / 10^6$ (`softness`) and $w(b) = 2 e^{-\kappa(2b + 8)}$,

$$
G_L(x) \ge \frac{\nu\thinspace w(192)}{16}(1 + R(x))^{-384\kappa},
\qquad
U_L \ge \frac{w(8)}{6}.
$$

Since $w(192), w(8) \ge 9/5$ and $384\kappa \le 1/2048$, these simplify to
the explicit bounds $G_L(x) \ge (\nu/9)(1 + R(x))^{-1/2048}$ and
$U_L \ge 3/10$. [BoseCenter](../QXY/BoseCenter.lean) proves `Stable` for every
$\nu \ge 2^{15456}$. Finally, `thermal_edges` in
[BoseTransition](../QXY/BoseTransition.lean) uses the disjointness of
$U_L \to 0$ and a uniform positive stiffness floor to set
$u = \inf\lbrace\beta > 0 : \neg\thinspace\mathrm{shortRange}(\nu, \beta)\rbrace$ and
$v = \sup\lbrace\beta > 0 : \neg\thinspace\mathrm{algebraicRange}(\nu, \beta)\rbrace$,
establishing $0 < u \le v \le 1$ without requiring an all-temperature dichotomy
for the Bose–Hubbard model.
