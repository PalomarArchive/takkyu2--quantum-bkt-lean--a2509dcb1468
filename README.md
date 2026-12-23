# Berezinskii–Kosterlitz–Thouless Transitions in the Two-Dimensional Quantum XY and Bose–Hubbard Models

Consider two microscopic quantum lattice models with continuous $U(1)$ symmetry
on the periodic two-dimensional square torus $\Lambda_L = (\mathbb{Z} / L\mathbb{Z})^2$
of arbitrary integer side length $L \ge 4$ (parameterized in Lean by $L = n + 4$,
$n \in \mathbb{N}$). Throughout, write $R(x) = \max(\mathrm{rad}(x_1), \mathrm{rad}(x_2))$
for the periodic $\ell^\infty$ distance from the origin,
$d(x) = \mathrm{rad}(x_1) + \mathrm{rad}(x_2)$ for the periodic $\ell^1$ graph
distance, and $Z_L(\theta)$ for the partition function obtained by attaching a
total phase twist $\theta \in \mathbb{R}$ across a single periodic seam normal
to coordinate axis $i \in \lbrace\text{horizontal}, \text{vertical}\rbrace$. Define the
dimensionless helicity modulus and the spatial average of the equal-time
two-point function $G_L(x)$ by

$$
U_L = \beta \Upsilon_{i, L}
  = -\left.\frac{\partial^2}{\partial\theta^2}\log Z_L(\theta)\right\vert_{\theta = 0},
\qquad
O_L = \frac{1}{L^2} \sum_{x \in \Lambda_L} G_L(x).
$$

This formalization proves positive-temperature Berezinskii–Kosterlitz–Thouless
(BKT) transitions at fixed microscopic interactions for both models:

### 1. Zero-field ferromagnetic quantum XY model

For every positive integer or half-integer spin $S = (m + 1)/2$ ($m \in \mathbb{N}$,
shifted spin scale $A = S + 1/2$) and every coupling $J > 0$, counting each
undirected nearest-neighbor bond $\langle x, y \rangle$ once on the full
$(2S + 1)^{L^2}$-dimensional Hilbert space (with no magnetization projection),

$$
H = -J \sum_{\langle x, y \rangle} \bigl(S_x^+ S_y^- + S_x^- S_y^+\bigr),
\qquad
G_L(x) = \langle S_0^+ S_x^- \rangle_{\beta, L}.
$$

Let $D_L = 1 - Z_L(\pi/2) / Z_L(0)$ be the quarter-twist partition deficit,
and let $\alpha \in (7/40, 9/50)$ be the unique root in that interval of
$[2(1 - \alpha)^2 - 1]^2 = \alpha (1 - \alpha)^2$. For every fixed
$(S, J, \beta)$ with $J, \beta \in (0, \infty)$, the even-period decay rate

$$
\mu = \sup_{N \ge 4,\thinspace N\text{ even}}
  \frac{1}{N} \log \frac{\alpha}{D_N}
  = \lim_{L \to \infty,\thinspace L\text{ even}} \frac{-\log D_L}{L}
  = \lim_{L \to \infty,\thinspace L\text{ even}} \frac{-\log U_L}{L}
$$

is finite, nonnegative, and independent of the axis $i$, and governs a sharp
**all-spin, fixed-temperature dichotomy** whose consequences in the right-hand
column hold for **every integer side length $L \ge 4$** (odd and even alike):

| Phase | Equivalent finite-box criterion | Correlations and dimensionless stiffness (all $L \ge 4$) |
| --- | --- | --- |
| Exponential ($\mu > 0$) | $D_N < \alpha$ for some even $N \ge 4$ | For every $0 < r < \mu$, $G_L(x) \le C_r e^{-r R(x)}$ and $U_L \le C_r L^2 e^{-r L}$, with $U_L \to 0$ |
| Algebraic ($\mu = 0$) | $D_N \ge \alpha$ for all even $N \ge 4$ | $G_L(x) \ge c (1 + R(x))^{-8}$ and $U_L > 2/25$ (with $U_L \ge \alpha$ for even $L$) |

At every fixed $(S, J, \beta)$, both phases obey the algebraic upper bound
$G_L(x) \le A^2 (1 + d(x))^{-1 / [128 (1 + \beta J A^2)]}$ and absence of
condensation ($O_L \to 0$). Every spin enters the exponential phase whenever
$\beta J A^2 \le 1/32$ (giving $G_L(x) \le 2 A^2 \cdot 2^{-R(x)}$ and
$U_L \le 16 L^2 \cdot 2^{-L}$), while every fixed spin $S \ge 196$ enters the
algebraic phase along an unbounded low-temperature half-line:

| Spin range | Inverse-temperature condition | Certified phase |
| --- | --- | --- |
| All $S \ge 1/2$ | $\beta J (S + 1/2)^2 \le 1/32$ | Exponential phase |
| $S \ge 196$ | $\beta J \ge 13$ | Algebraic phase |
| $S \ge 500$ | $\beta J \ge 8/5$ | Algebraic phase |
| $S \ge 700$ | $\beta J \ge 1$ | Algebraic phase |

Because the exponential phase is open in $\beta > 0$, every fixed $S \ge 196$
and $J > 0$ admits finite positive transition endpoints $0 < u \le v < \infty$
such that $(0, u)$ lies in the exponential phase, both $u$ and $[v, \infty)$
lie in the algebraic phase, and every left neighborhood of $v$ meets the
exponential phase.

### 2. Grand-canonical untruncated soft-core Bose–Hubbard model

Fixing hopping $t = 1$, on-site repulsion $U_{\mathrm{int}} = 2$, and chemical
potential $\mu_{\mathrm{chem}} = 2\nu - 1$ for an integer well center
$\nu \in \mathbb{N}$ (retaining the constant shift $\nu^2$ per site),

$$
H = -\sum_{\langle x, y \rangle} \bigl(b_x^\dagger b_y + b_y^\dagger b_x\bigr)
    + \sum_{x \in \Lambda_L} (n_x - \nu)^2,
\qquad
G_L(x) = \langle b_0^\dagger b_x \rangle_{\beta, L}.
$$

At each fixed finite volume $L \ge 4$ and fixed $\beta > 0$, local occupation
ceilings are removed by taking the limit $m \to \infty$, and the resulting
partition function, inserted correlation trace, and complex twisted partition
function all equal the absolutely convergent sums over all canonical
$k$-particle sectors ($k \in \mathbb{N}$). For every $\nu \in \mathbb{N}$ and
$\beta > 0$, $G_L(x) \le C (1 + R(x))^{-\eta}$ ($C, \eta > 0$) and
$O_L \to 0$. Moreover, for every fixed $\nu \ge 2^{15456}$, the **same**
fixed Hamiltonian exhibits both phases across all integer periods $L \ge 4$:
exponential decay with $G_L(x) \le 2\beta^{-1} \cdot 2^{-R(x)}$ and
$U_L \le 16 L^2 \cdot 2^{-L}$ whenever $0 < \beta \le 1 / [1024(10^8 + \nu)]$, and
algebraic lower bounds $G_L(x) \ge (\nu / 9)(1 + R(x))^{-1/2048}$ with
uniform stiffness $U_L \ge 3/10$ whenever $\beta \ge 1$, yielding transition
endpoints $0 < u \le v \le 1$ such that $(0, u)$ lies in the short-range
regime, $(v, \infty)$ lies in the algebraic regime, every interval $[u, s)$
with $s > u$ contains a non-short-range point, and every interval $(s, v]$ with
$0 < s < v$ contains a non-algebraic point.

**Order of limits.** Microscopic parameters—namely $(S, J)$ for quantum XY, or
$(t = 1, U_{\mathrm{int}} = 2, \nu)$ for Bose–Hubbard—and inverse temperature
$\beta \in (0, \infty)$ are fixed first. In the Bose–Hubbard model, local
occupation ceilings are removed ($m \to \infty$) and twist derivatives at
$\theta = 0$ are evaluated at fixed finite volume $L$ before sending
$L \to \infty$. No zero-temperature limit, diagonal scaling of $\beta$ with $L$,
or interchange of differentiation with the thermodynamic limit is used.

[Independent specification](Challenge.lean) · [Proofs](Solution.lean) ·
[Proof guide](docs/Proof.md) · [Finite certificates](docs/Certificates.md) ·
[Module index](docs/Modules.md) · [Verification](docs/Verification.md) ·
[Metadata](formalization.yaml) · [Citation](CITATION.cff)

## Verified theorems

All eleven comparison targets listed in [comparator.json](comparator.json) are
closed propositions in the `QXY` namespace. The independent specification
[Challenge.lean](Challenge.lean) (300 physical lines, 15,246 bytes) imports only
`Mathlib` and places a single intentional `by sorry` placeholder at each target
theorem. The proof side starts from an independent copy of the model in
[QXY/Model.lean](QXY/Model.lean), assembles all eleven proofs in
[Solution.lean](Solution.lean) across 893 modules under [`QXY/`](QXY/), never
imports `Challenge.lean`, contains no unfinished proofs, and depends solely on
Lean's three standard axioms (`propext`, `Classical.choice`, and `Quot.sound`).

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`model_faithfulness`](Challenge.lean#L288) | Verifies spin quantization $2S = m + 1$, torus site/bond/state cardinalities ($L^2$, $2L^2$, $(m+2)^{L^2}$), simple nearest-neighbor bond geometry, off-site commutativity, on-site $\mathfrak{su}(2)$ commutation relations and quadratic Casimir $S(S+1)$, and symmetry, nonvanishing, and bond-sum form of $H$. | [Solution](Solution.lean#L23) |
| [`thermal_response`](Challenge.lean#L289) | Establishes $Z_L \ge (m+2)^{L^2} > 0$, $G_L(x) > 0$, Hermiticity of the twisted Hamiltonian, reality, positivity, evenness, $2\pi$-periodicity, and $Z_L(\theta) \le Z_L(0)$ of $Z_L(\theta)$, differentiability of $\log Z_L(\theta)$ with first derivative $0$ and second derivative $-U_L$ at $\theta = 0$, and $0 < D_L < 1$ with $D_L \le U_L$. | [Solution](Solution.lean#L25) |
| [`mass_criterion`](Challenge.lean#L290) | Proves existence and uniqueness of the threshold $\alpha \in (7/40, 9/50)$, nonnegativity, finiteness, and axis-independence of $\mu$, the finite-box characterization of $r < \mu$ and $\mu = 0$, openness of $\lbrace\beta > 0 : \mu > 0\rbrace$, and the exact even-period logarithmic rates of both $D_L$ and $U_L$. | [Solution](Solution.lean#L34) |
| [`all_spin_dichotomy`](Challenge.lean#L291) | Proves that every fixed $(m, J, \beta, i)$ lies in exactly one of `massivePhase` or `criticalPhase`, establishes equivalence of `massivePhase` with $\exists k,\thinspace D_{2k+4} < \alpha$, with $U_L \to 0$, and with exponential decay, and of `criticalPhase` with `algebraic`, and proves `criticalPhase` implies $U_L > 2/25$ for all $L \ge 4$ and $U_L \ge \alpha$ for even $L$. | [Solution](Solution.lean#L39) |
| [`power_law`](Challenge.lean#L292) | Proves the all-temperature algebraic upper bound $G_L(x) \le A^2 (1 + d(x))^{-1/[128(1 + \beta J A^2)]}$ for all $L \ge 4$ and vanishing spatial average $O_L \to 0$. | [Solution](Solution.lean#L60) |
| [`high_temperature`](Challenge.lean#L293) | For every spin and coupling with $\beta J A^2 \le 1/32$, proves membership in `massivePhase` together with $G_L(x) \le 2 A^2 \cdot 2^{-R(x)}$ and $U_L \le 16 L^2 \cdot 2^{-L}$ for all $L \ge 4$. | [Solution](Solution.lean#L69) |
| [`bkt_transition`](Challenge.lean#L294) | Proves existence of a fixed-spin BKT transition (`transition m J`) for every $S \ge 196$ and every $J > 0$, together with membership in `criticalPhase` on the three unbounded low-temperature rays ($S \ge 196, \beta J \ge 13$; $S \ge 500, \beta J \ge 8/5$; $S \ge 700, \beta J \ge 1$). | [Solution](Solution.lean#L74) |
| [`full_fock`](Challenge.lean#L295) | Verifies that every natural occupation configuration belongs to a unique canonical sector `Sector n k`, verifies the exact bosonic matrix elements $\sqrt{\sigma_x \tau_y}$ of `sectorMove k x y` (supported on pairs $\sigma, \tau$ satisfying $\sigma + \delta_y = \tau + \delta_x$), and proves convergence as $m \to \infty$ and equality with the full canonical sector sums (`HasSum`) for the grand partition function, equal-time correlation, and complex twisted trace. | [Solution](Solution.lean#L87) |
| [`bose_response`](Challenge.lean#L296) | Proves positivity, upper bound by `grand`, evenness, $2\pi$-periodicity, and differentiability of $\log Z_L(\theta)$ after ceiling removal, with first derivative $0$, second derivative $-U_L < 0$ at $\theta = 0$, and convergence of the truncated curvatures $-Z_{L, m}''(0) / Z_{L, m}(0)$ to $U_L$. | [Solution](Solution.lean#L101) |
| [`bose_power_law`](Challenge.lean#L297) | For every integer well center $\nu \in \mathbb{N}$ and every $\beta > 0$, proves a volume-uniform algebraic upper bound $G_L(x) \le C (1 + R(x))^{-\eta}$ ($C, \eta > 0$) and absence of condensation $O_L \to 0$. | [Solution](Solution.lean#L108) |
| [`bose_bkt`](Challenge.lean#L298) | Proves disjointness of `shortRange` and `algebraicRange`, establishes explicit exponential decay for $0 < \beta \le 1/[1024(10^8 + \nu)]$, proves $U_L \ge 3/10$ and $G_L(x) \ge (\nu/9)(1 + R(x))^{-1/2048}$ for all $\beta \ge 1$ whenever $\nu \ge 2^{15456}$, and constructs finite transition endpoints $0 < u \le v \le 1$ at fixed interaction. | [Solution](Solution.lean#L113) |

## Reading the specification

In [Challenge.lean](Challenge.lean), the natural indices `m : ℕ` and `n : ℕ`
encode the spin $S = (m + 1)/2$ and the torus side length $L = n + 4$, so
$S = 1/2, L = 4$ corresponds to $m = n = 0$ and $S = 196$ corresponds to
$m = 391$.

| Component | Meaning |
| --- | --- |
| [Torus, bonds, and arcs](Challenge.lean#L19) | `Site n = ZMod (n + 4) × ZMod (n + 4)`. Each site carries one horizontal (`false`) and one vertical (`true`) outgoing edge, so `Bond n` counts each undirected nearest-neighbor edge once ($2L^2$ bonds) and `Arc n` records both orientations ($4L^2$ directed arcs). `rad` and `R` give the periodic coordinate and $\ell^\infty$ distances from the origin. |
| [Spin operators and Hamiltonian](Challenge.lean#L42) | On `State m n = Site n → Fin (m + 2)`, site label $q \in \lbrace 0, \dots, 2S\rbrace$ encodes $S_x^z = q - S$ (`vertical`). `raise` sends $q \mapsto q + 1$ with matrix element $\sqrt{(q + 1)(2S - q)}$, `lower` is its transpose, and `H` sums $-J\thinspace S_{\mathrm{dst}(a)}^+ S_{\mathrm{src}(a)}^-$ over all directed arcs (corresponding to $-2J(S_x^x S_y^x + S_x^y S_y^y)$ per undirected bond). |
| [Seam twist and response](Challenge.lean#L55) | `cross i a` equals $+1$ (or $-1$) on arcs crossing the periodic seam along axis $i$ in the positive (or negative) direction and $0$ elsewhere. `twistedH` multiplies each arc by $e^{i\theta\thinspace\mathrm{cross}}$, `D` is $1 - Z_L(\pi/2)/Z_L(0)$, and `U` is $-\partial_\theta^2 \log Z_L(\theta)\big\vert_{\theta = 0}$ (`thermal_response` proves true differentiability at $\theta = 0$, so `U` never invokes Lean's default value of `deriv`). |
| [Threshold, mass, and phases](Challenge.lean#L72) | `alpha` is the unique solution of $[2(1 - \alpha)^2 - 1]^2 = \alpha(1 - \alpha)^2$ in $(7/40, 9/50)$. `mass` is the supremum of $N^{-1} \log(\alpha / D_N)$ over even side lengths $N = 2k + 4$. `massivePhase` requires $\mu > 0$, exponential decay at every $0 < r < \mu$, and $U_L \to 0$; `criticalPhase` requires $\mu = 0$ and `algebraic` (lower bound $c(1 + R)^{-8}$, upper bound $C(1 + R)^{-\eta}$, $U_L \ge 2/25$, and $O_L \to 0$). |
| [Bose–Hubbard truncation and full Fock space](Challenge.lean#L181) | Inside `namespace QXY.Bose`, the index `m` is reused as the local occupation ceiling $m + 1$: `create` sends local occupation $q \mapsto q + 1$ with matrix element $\sqrt{q + 1}$, `well` applies $(n_x - \nu)^2$ (so repulsion is $2$, chemical potential is $2\nu - 1$, and $\nu^2$ is retained per site), and `grand`, `green`, and `angled` take `limUnder atTop` as $m \to \infty$ at fixed $(L, \nu, \beta, \theta)$. `Sector n k` collects all $k$-particle states, and `full_fock` proves both ceiling-limit convergence and exact `HasSum` over all $k \in \mathbb{N}$. |
| [Transition endpoints](Challenge.lean#L100) | In quantum XY (`transition`), openness of the massive phase places both endpoints $u$ and $v$ inside `criticalPhase`, with $(0, u)$ massive, $[v, \infty)$ critical, and every interval $(s, v)$ ($0 < s < v$) containing a `massivePhase` point. In Bose–Hubbard (`BoseBKT`), $0 < u \le v \le 1$ satisfy `shortRange` on $(0, u)$ and `algebraicRange` on $(v, \infty)$, every interval $[u, s)$ with $s > u$ contains a non-`shortRange` point, and every interval $(s, v]$ with $0 < s < v$ contains a non-`algebraicRange` point (permitting the endpoints $u$ and $v$ themselves as witnesses, without fixing endpoint membership). |

## How the proof works

The formalization combines six main analytical arguments together with
kernel-checked rational certificates:

1. **Positivity, winding moments, and all-temperature upper bounds.**
   Expanding $e^{-\beta H}$ into finite ordered hopping words yields a
   nonnegative weight for every word whose seam-twist dependence is purely
   $e^{i\theta W_i}$, giving $U_L = \mathbb{E}[W_i^2]$ and
   $D_L = \mathbb{E}[1 - \cos(\pi W_i / 2)] \le U_L$. Isolating a single
   non-contractible row yields an explicit exponential lower bound on $D_L$,
   keeping $\mu < \infty$. On the upper-bound side, a Lie product limit and
   reflection-maximizing trace inequality combine with a real site-occupation
   gauge transformation and logarithmic shell trial function to establish the
   all-temperature power-law decay of $G_L(x)$ and absence of condensation
   ($O_L \to 0$), while directed path-witness counting gives explicit
   exponential decay for $\beta J A^2 \le 1/32$.
2. **Two-replica double cover and sharp even-period doubling.**
   For arbitrary spin $S = (m + 1)/2$, a symmetric-power trace identity expresses
   the two-replica local trace as the difference of degree $m + 1$ and $m - 1$
   symmetric traces, closing a positive cone of bond words in both mixed and
   planar bases. Gluing rectangular tori through a two-sheeted cover yields
   $(1 - d)^2 P_L \ge [2(1 - d)^2 - 1]^2$ for $D_L \le d \le 1/4$, where $P_L$
   is the product of the two doubling partition ratios. Comparing total twist
   curvatures gives $P_L U_{2L} \le U_L$ (forcing $U_L > 2/25$ on every period
   whenever $\mu = 0$), while spatial transfer matrices in conserved flux sectors
   give the sharp quadratic recursion $P_L D_{2L} \le D_L^2$. When $D_N < \alpha$
   at any even box $N$, dyadic doubling and cylinder interpolation deliver
   exponential decay of $G_L$ and $U_L$ at every rate $0 < r < \mu$ across all
   integer periods $L \ge 4$, together with exact even-period rates for both
   $D_L$ and $U_L$.
3. **Two-cut Ward identities and pointwise algebraic lower bounds.**
   When $\mu = 0$, the all-period stiffness floor $U_L > 2/25$ combines with
   two-time four-point current bounds, equal-time comparison, and a two-cut
   Ward identity propagating across concentric square shells to force at least
   one site on every shell $k \le R \le k + 1$ to exceed a constant multiple of
   $(k + 1)^{-2}$. Reflecting across axes and joining the two coordinates yields
   $G_L(x) \ge c (1 + R(x))^{-8}$, completing the all-spin dichotomy without
   assuming monotonicity in $\beta$ or any spin lower bound.
4. **Short imaginary-time slabs and multiscale integer-current repair.**
   To place a fixed $(S, J, \beta)$ in the algebraic phase, it suffices by the
   dichotomy to obtain any uniform positive lower bound $U_L \ge \delta > 0$
   along arbitrarily large even tori in one direction (since $\mu > 0$ would
   force $U_L \to 0$). Cutting out a short time slab expresses hopping
   differences as integer currents with divergence fixed by endpoint
   occupations. Local linear Dirichlet repairs on nested square annuli and
   multiscale midpoint regrouping absorb sparse defect sets while preserving a
   nonzero total winding against an arbitrary exterior winding offset.
5. **Certified low-temperature half-lines down to spin 196.**
   For $S \ge 196$ and $\beta J \ge 13$, cutting out a slab of length
   $a = 6.1 / A^2$ combines a clipped magnetization tilt on independent sets
   with degree-by-degree positive inversion of signed hop moments across
   seventeen certified normalized-midpoint intervals covering
   $|c_{\mathrm{mid}}| \le 31/100$
   ([`DegreeGrid1`](QXY/DegreeGrid1.lean)–[`DegreeGrid17`](QXY/DegreeGrid17.lean)),
   bounding the joint failure probability of any independent defect set $I$ by
   $(25.5 \times 10^{-6})^{|I|}$. A checkerboard dimer covering connects arbitrary defect sets to
   independent sets, while a kernel-checked sixty-term discrete Gaussian mixture
   ([`FilmNodes`](QXY/FilmNodes.lean)) allows local failure rates up to
   $26 \times 10^{-6}$, leaving a strict margin ($25.5 < 26$) through the
   time-grid limit and yielding $U_L \ge e^{-18 \cdot 0.58} / 4 > 0$. Parallel
   two-width certificates give the warmer rays $\beta J \ge 8/5$ ($S \ge 500$)
   and $\beta J \ge 1$ ($S \ge 700$).
6. **Full-Fock Bose–Hubbard traces and fixed-interaction transition.**
   For the soft-core Bose–Hubbard Hamiltonian with quadratic well $(n_x - \nu)^2$,
   maximum-occupation pressure bounds control the partition function and
   one-body insertions uniformly in the local ceiling $m + 1$ at scale
   $B = 10^8 + \nu + \beta^{-1/2}$. Monotone word coupling removes the ceiling
   at fixed volume, a fourfold-hopping majorant justifies termwise twist
   differentiation, and particle-number block decomposition identifies all three
   limits with absolutely convergent sums over canonical sectors. Explicit high-
   and low-temperature slab bounds (with dipole test currents and unit-winding
   trials) then yield both phases and finite transition endpoints for every
   fixed $\nu \ge 2^{15456}$.

### Where to find each step

* [Model](QXY/Model.lean), [Casimir](QXY/Casimir.lean),
  [Statements](QXY/Statements.lean), [Words](QXY/Words.lean),
  [AngleLaw](QXY/AngleLaw.lean), [Variance](QXY/Variance.lean),
  [RowFloor](QXY/RowFloor.lean), [Power](QXY/Power.lean), and
  [High](QXY/High.lean) establish model faithfulness, thermal response,
  all-temperature power-law decay, and the high-temperature exponential region.
* [SymDifference](QXY/SymDifference.lean), [CoverBounds](QXY/CoverBounds.lean),
  [RatioProduct](QXY/RatioProduct.lean), [Stiffness](QXY/Stiffness.lean),
  [Doubling](QXY/Doubling.lean), [Massive](QXY/Massive.lean),
  [FourPoint](QXY/FourPoint.lean), [ShellWard](QXY/ShellWard.lean),
  [Axis](QXY/Axis.lean), [Open](QXY/Open.lean), and
  [Massless](QXY/Massless.lean) prove the exact mass criterion and the
  all-spin dichotomy.
* [Low](QXY/Low.lean), [MarkedRay](QXY/MarkedRay.lean),
  [ThresholdMeter](QXY/ThresholdMeter.lean),
  [CompleteRange](QXY/CompleteRange.lean), [FilmWin](QXY/FilmWin.lean),
  [SparseCost](QXY/SparseCost.lean), [FrameLimit](QXY/FrameLimit.lean),
  [Spin196](QXY/Spin196.lean), [Endpoints](QXY/Endpoints.lean), and
  [Transition](QXY/Transition.lean) construct the low-temperature rays and
  transition endpoints for quantum XY.
* [DensityBound](QXY/DensityBound.lean), [FullTrace](QXY/FullTrace.lean),
  [GrandResponse](QXY/GrandResponse.lean), [RealSectors](QXY/RealSectors.lean),
  [FockTwist](QXY/FockTwist.lean), [BoseParticle](QXY/BoseParticle.lean),
  [HighBose](QXY/HighBose.lean), [PowerBose](QXY/PowerBose.lean),
  [BoseClocks](QXY/BoseClocks.lean), [BoseCenter](QXY/BoseCenter.lean),
  [ColdGreen](QXY/ColdGreen.lean), [ColdStiff](QXY/ColdStiff.lean),
  [BoseRegions](QXY/BoseRegions.lean), and
  [BoseTransition](QXY/BoseTransition.lean) establish the full-Fock
  Bose–Hubbard response, upper bounds, and BKT transition.

See [docs/Proof.md](docs/Proof.md) for a detailed section-by-section proof
roadmap, [docs/Certificates.md](docs/Certificates.md) for the exact finite
rational certificates, and [docs/Modules.md](docs/Modules.md) for the complete
dependency-ordered index of all 893 `QXY/` modules.

## Scope and background

The formalization proves positive-temperature BKT transitions and the all-spin
dichotomy under explicit sufficient parameter conditions. The following
questions lie outside the scope of this repository:

* **Sharp transition structure:** equality of the two endpoints $u$ and $v$,
  exclusion of re-entrant behavior between $u$ and $v$, determination of the
  Nelson–Kosterlitz universal jump value, and exact critical correlation
  exponents.
* **Small spins and Bose–Hubbard dichotomy:** existence of a low-temperature
  algebraic phase for quantum XY spins $S < 196$ (in particular $S = 1/2$),
  an all-temperature dichotomy for the Bose–Hubbard model, and sharp or optimal
  spin or well-center thresholds.
* **Zero-temperature and dynamical observables:** zero-temperature ground
  states, optical Drude weights, and uniqueness of infinite-volume Gibbs states.

Every numerical table in this repository is a finite exact rational witness
checked directly by the Lean kernel; no floating-point approximation, Monte
Carlo simulation, or external solver enters any proof. Background references
consulted for context (none is assumed as a dependency):

* **J. Fröhlich (2024)**, *Phase transitions, spontaneous symmetry breaking,
  and Goldstone's theorem*, in *Encyclopedia of Condensed Matter Physics*, 2nd
  ed., Elsevier, 158–173
  ([DOI](https://doi.org/10.1016/B978-0-323-90800-9.00275-4),
  [arXiv:2312.00615](https://arxiv.org/abs/2312.00615), p. 20, item 4):
  highlights the BKT transition for the two-dimensional quantum XY model as an
  open problem in mathematical physics.
* **C. Benassi, J. Fröhlich, and D. Ueltschi (2017)**, *Decay of correlations
  in 2D quantum systems with continuous symmetry*, Ann. Henri Poincaré **18**,
  2831–2847 ([DOI](https://doi.org/10.1007/s00023-017-0571-4),
  [arXiv:1612.02478](https://arxiv.org/abs/1612.02478), Theorem 6.1 and
  Section 7): power-law upper bounds under continuous symmetry; all lattice
  estimates and constants here are proved from first principles in Lean.
* **C. Benassi, B. Lees, and D. Ueltschi (2016)**, *Correlation inequalities
  for the quantum XY model*, J. Stat. Phys. **164**, 1157–1166
  ([DOI](https://doi.org/10.1007/s10955-016-1580-2),
  [arXiv:1510.03215](https://arxiv.org/abs/1510.03215), Theorems 1 and 3):
  quantum XY correlation inequalities for $S = 1/2$ at positive temperature and
  $S = 1$ in the ground state; the general-spin finite-temperature two-replica
  identities used here are proved independently in Lean.
* **J. Fröhlich and T. Spencer (1981)**, *The Kosterlitz–Thouless transition in
  two-dimensional Abelian spin systems and the Coulomb gas*, Commun. Math.
  Phys. **81**, 527–602 ([DOI](https://doi.org/10.1007/BF01208273)): classical
  proof of the BKT transition in two-dimensional Abelian spin models.
* **D. van Engelenburg and M. Lis (2023)**, *An elementary proof of phase
  transition in the planar XY model*, Commun. Math. Phys. **399**, 85–104
  ([DOI](https://doi.org/10.1007/s00220-022-04550-3),
  [arXiv:2110.09465](https://arxiv.org/abs/2110.09465)): loop and height
  methods for power-law lower bounds in the classical planar XY model.
* **B. Capogrosso-Sansone, Ş. G. Söyler, N. Prokof'ev, and B. Svistunov
  (2008)**, *Monte Carlo study of the two-dimensional Bose–Hubbard model*,
  Phys. Rev. A **77**, 015602
  ([DOI](https://doi.org/10.1103/PhysRevA.77.015602),
  [arXiv:0710.2703](https://arxiv.org/abs/0710.2703)): quantum Monte Carlo
  background for the two-dimensional Bose–Hubbard phase diagram; no simulation
  data enter any proof here.

## Verification

Verification requires Lean 4.36.0 and the pinned Mathlib v4.36.0 specified in
[lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json),
together with Git, Bash, `elan`, and Python 3.10 or newer. From the repository
root, fetch the pinned Mathlib cache once and run the single-pass verification
and dual-kernel comparison scripts:

```sh
python3 -B scripts/check.py --manifest
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1 OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
export BLIS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1 PYTHONHASHSEED=0
lake exe cache get
VERIFY_JOBS=2 ./scripts/verify.sh
./scripts/compare.sh
```

The offline command `python3 -B scripts/check.py --manifest` checks the SHA-256
fingerprints of all 897 Lean sources and 11 verification support files against
[docs/verification/sources.sha256](docs/verification/sources.sha256) without
invoking Lean. [`scripts/verify.sh`](scripts/verify.sh) audits package
metadata, the canonical Apache-2.0 license text, pinned dependency checkouts,
`module` headers, file-size and line-count limits, prohibited tokens, and
import-graph reachability; performs a single clean build of all 895 buildable
modules from an empty output directory using at most two single-threaded Lean
workers; checks [Axioms.lean](Axioms.lean) in parallel with eleven
independently restated theorems in a fresh namespace; and executes
[`scripts/Interface.lean`](scripts/Interface.lean) to audit all 14,286 local
kernel declaration entries (14,212 distinct names) in `Solution` and all 100
non-placeholder declarations in `Challenge`. [`scripts/compare.sh`](scripts/compare.sh) rechecks the verified
build artifacts, exports `Challenge` and `Solution` via `leanexport`, validates
that [comparator.json](comparator.json) omits `external_kernels`, writes a
temporary configuration enabling `con-ron --jobs=2 --verified`, and runs Lake
Comparator so that both `con-ron` and Lean's default kernel independently accept
all eleven targets. See [docs/Verification.md](docs/Verification.md) for
measured timings, memory usage, platform details, and `PalomarSubmission`
static-check records.

## Provenance, licensing, and Palomar preflight

This standalone Lean 4.36.0 repository is authored and maintained by Kou Misaki
(Sakana AI, [ORCID 0009-0002-7439-7066](https://orcid.org/0009-0002-7439-7066))
and released under the [Apache License 2.0](LICENSE). Under the author's
research direction and specification review, OpenAI Codex designed and
implemented the Lean proofs, rational certificates, verification scripts, and
documentation. The finite-dimensional product limit in
[QXY/ProductLimit.lean](QXY/ProductLimit.lean) was adapted from `XXZ/Gate.lean`
in the author's companion Apache-2.0 repository
[`square-xxz-lean`](https://github.com/takkyu2/square-xxz-lean), and the
standalone verification and verified-export harness was adapted from
[`square-interchange-lean`](https://github.com/takkyu2/square-interchange-lean)
and [`spin1-nematic-lean`](https://github.com/takkyu2/spin1-nematic-lean); all
BKT proof modules are independent. The checks recorded here constitute a local
self-assessment rather than independent peer review.

Citation metadata is provided in [CITATION.cff](CITATION.cff), and
[formalization.yaml](formalization.yaml) follows Palomar's v0.4 layout (written
in the JSON subset of YAML so both YAML parsers and `scripts/check.py` read it
directly). The manual GitHub Actions workflow
[`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml)
invokes `PalomarRegistry/PalomarSubmission` on `palomar-standard-v1` to run a
mechanical preflight check prior to registry submission (which requires the
repository to be public).
