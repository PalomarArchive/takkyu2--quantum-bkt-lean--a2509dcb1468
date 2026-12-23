# Finite Rational Certificates

[Overview](../README.md) · [Proof guide](Proof.md) ·
[Module index](Modules.md) · [Verification](Verification.md)

Every numerical table in this formalization serves purely as a finite witness
for inequalities that Lean verifies from first principles. Regardless of how
the integer tables were searched offline, the Lean kernel reconstructs and
checks every required inequality directly from the stored natural numbers.
Regions that cannot be enumerated finitely are covered by continuous interval
enclosures or induction over all remaining degrees and scales. No table is
assumed as an axiom, and no floating-point arithmetic, random sampling, or
external solver enters the verification. Every finite decimal below denotes an
exact rational number, and every certificate file is hashed alongside the rest
of the Lean source tree in
[docs/verification/sources.sha256](verification/sources.sha256).

## 1. Seventeen midpoint intervals for spin 196

By [UpperSpin](../QXY/UpperSpin.lean) and
[PositiveTurn](../QXY/PositiveTurn.lean), reversing jump signs leaves the
target weights invariant, reducing the degree-by-degree positive inversion to
normalized midpoint magnitudes $|c_{\mathrm{mid}}| \le 31/100$ at step size
$h \le 1/393$. Each row below specifies a closed interval in units of
$10^5 |c_{\mathrm{mid}}|$ (`lo` and `hi`), together with the witness parameters
`span` from [`Panel`](../QXY/WidthTable.lean#L49) and `depth`, `short`, and
`long` from [`Book`](../QXY/Booking.lean#L42).

| File | `lo` | `hi` | `span` | `depth` | `short` | `long` |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [DegreeGrid1](../QXY/DegreeGrid1.lean#L15) | 0 | 11329 | 136 | 50 | 94 | 198 |
| [DegreeGrid2](../QXY/DegreeGrid2.lean#L15) | 11329 | 13741 | 131 | 48 | 89 | 193 |
| [DegreeGrid3](../QXY/DegreeGrid3.lean#L15) | 13741 | 15208 | 127 | 46 | 87 | 191 |
| [DegreeGrid4](../QXY/DegreeGrid4.lean#L15) | 15208 | 16233 | 125 | 45 | 85 | 189 |
| [DegreeGrid5](../QXY/DegreeGrid5.lean#L15) | 16233 | 17072 | 123 | 44 | 83 | 187 |
| [DegreeGrid6](../QXY/DegreeGrid6.lean#L15) | 17072 | 17789 | 121 | 43 | 82 | 186 |
| [DegreeGrid7](../QXY/DegreeGrid7.lean#L15) | 17789 | 18464 | 120 | 43 | 80 | 184 |
| [DegreeGrid8](../QXY/DegreeGrid8.lean#L15) | 18464 | 19107 | 118 | 42 | 79 | 183 |
| [DegreeGrid9](../QXY/DegreeGrid9.lean#L15) | 19107 | 19773 | 117 | 42 | 78 | 182 |
| [DegreeGrid10](../QXY/DegreeGrid10.lean#L15) | 19773 | 20480 | 115 | 41 | 77 | 181 |
| [DegreeGrid11](../QXY/DegreeGrid11.lean#L15) | 20480 | 21258 | 113 | 40 | 75 | 179 |
| [DegreeGrid12](../QXY/DegreeGrid12.lean#L15) | 21258 | 22170 | 111 | 39 | 74 | 178 |
| [DegreeGrid13](../QXY/DegreeGrid13.lean#L15) | 22170 | 23262 | 108 | 38 | 72 | 176 |
| [DegreeGrid14](../QXY/DegreeGrid14.lean#L15) | 23262 | 24654 | 104 | 37 | 69 | 173 |
| [DegreeGrid15](../QXY/DegreeGrid15.lean#L15) | 24654 | 26494 | 100 | 35 | 66 | 170 |
| [DegreeGrid16](../QXY/DegreeGrid16.lean#L15) | 26494 | 29094 | 92 | 33 | 61 | 165 |
| [DegreeGrid17](../QXY/DegreeGrid17.lean#L15) | 29094 | 31000 | 88 | 31 | 53 | 157 |

### How each row is verified

1. **Bit-packed rational tables.** In [WidthTable](../QXY/WidthTable.lean),
   `item s n j` extracts the $j$-th $s$-bit field of a natural number $n$ via
   `(n >>> (j * s)) % (1 <<< s)`. Row $N$ of `levels` is packed in 24-bit
   fields: field $0$ stores `top N`, field $2j$ ($j \ge 1$) stores the width
   scaled by $10^4$ (with initial width $N$ at $j = 0$), and field $2j + 1$
   stores the rate scaled by $10^6$. Probability tables in
   [Booking](../QXY/Booking.lean) are packed in 68-bit fields with common
   denominator `unitPrice = 10^20`.
2. **Exact rational exponential majorants.**
   [RatioChecks](../QXY/RatioChecks.lean) tracks denominator positivity and
   lifts integer checks to real inequalities. In
   [ExponentialChecks](../QXY/ExponentialChecks.lean), `exp_quotient` proves
   that for $d, k > 0$, $x \le n / d$, and $n < 2kd$,
   $e^x \le \bigl((2kd + n) / (2kd - n)\bigr)^k$.
   `boundExp` applies this bound with denominator $10^8$ and $k = 32$.
   [WidthChecks](../QXY/WidthChecks.lean) and
   [TicketChecks](../QXY/TicketChecks.lean) verify the width recurrences
   between consecutive degrees and the final insertion tests.
3. **Kernel-checked finite scans.** In [BookTest](../QXY/BookTest.lean),
   `certify` checks width consistency together with six conditions (base
   parameters, index bounds, deletion, forward step, reverse step, and payout).
   At the end of each table—for instance,
   [`widths`](../QXY/DegreeGrid1.lean#L465) and
   [`checked`](../QXY/DegreeGrid1.lean#L469) in `DegreeGrid1.lean`—Lean
   evaluates the finite Boolean check by `decide +kernel`, and
   [`scan_spec`](../QXY/WidthTable.lean#L33) converts the finite scan into
   universally quantified statements over all indices in the range.
4. **Gap-free coverage and high-degree tails.**
   [BookExcess](../QXY/BookExcess.lean) extends the erasure bound through 100
   additional clocks, and [TransferTail](../QXY/TransferTail.lean),
   [FarEntry](../QXY/FarEntry.lean), and [FullCover](../QXY/FullCover.lean)
   attach the inductive tail covering all larger clock counts.
   [CompleteRange](../QXY/CompleteRange.lean) verifies the junction conditions
   for `trusted1` through `trusted17` and concludes `Spans 0 31000`, leaving
   no unverified gap between intervals.

To keep peak concurrent memory low during parallel builds, the seventeen
modules `DegreeGrid1`–`DegreeGrid17` are chained into four staggered import
columns (`k` imports `k - 4` for $k \ge 5$). Each check is isolated in ordinary
proof modules and never enters `Challenge.lean`.

## 2. Continuous tilts and all integer currents

[FilmNodes](../QXY/FilmNodes.lean) defines a list of 30 Gaussian atoms, and
[FilmList](../QXY/FilmList.lean) pairs each atom with its reflection to form a
symmetric 60-term discrete Gaussian mixture. In
[FilmSpot](../QXY/FilmSpot.lean), each atom carries weight $a / 10^{36}$ and
center $(p - r) / 16$.

| Verified quantity | Finite certificate | Extension beyond the table |
| --- | --- | --- |
| Real exponential moments | [FilmIntervals](../QXY/FilmIntervals.lean) defines the two-sided chord test across 128 intervals covering $[0, 16)$, evaluated by [`testShort`](../QXY/FilmNodes.lean#L73) and [`testLong`](../QXY/FilmNodes.lean#L74) for both angular scales (`shortTilt` and `longTilt`) | Reflected chord interpolation ([FilmChord](../QXY/FilmChord.lean)), outer quadratic majorant ([FilmOutside](../QXY/FilmOutside.lean)), and assembly ([FilmControl](../QXY/FilmControl.lean)) |
| Nonnegative integer lower bound | [`lower_grid`](../QXY/FilmCounts.lean#L39) checks $0 \le k < 26$ | For $k \ge 26$ the required lower allowance vanishes, so nonnegativity suffices |
| Nonnegative integer upper bound | [`upper_grid`](../QXY/FilmCounts.lean#L40) checks $0 \le k \le 66$ | `drift_bound` and `full_cap` in [FilmInfinite](../QXY/FilmInfinite.lean) cover all $k > 66$ |

[PixelUnit](../QXY/PixelUnit.lean) encloses real quantities in dyadic intervals
of resolution $2^{-736}$, [PixelExp](../QXY/PixelExp.lean) encloses negative
exponentials by rational bounds and squares 64 times, and
[PixelSteps](../QXY/PixelSteps.lean) evaluates adjacent Gaussian grid points
via a two-term recurrence while proving interval containment at every step.

## 3. Multiscale finite-step certificates and spins 500 and 700

[StarReady](../QXY/StarReady.lean) bounds the first annular square correction
with attenuation $173/200$, and
[SquareRows1](../QXY/SquareRows1.lean)–[SquareRows6](../QXY/SquareRows6.lean)
certify the first eighteen multiscale transitions.
[TailCap](../QXY/TailCap.lean), [TailRates](../QXY/TailRates.lean), and
[TailStage](../QXY/TailStage.lean) continue inductively to all larger scales.
In [StarterBook](../QXY/StarterBook.lean), the initial allowed failure rate is
$46 / 10^6$; subtracting the $20 / 10^6$ launch price in
[FilmPrice](../QXY/FilmPrice.lean) leaves $26 / 10^6$ in
[FilmWin](../QXY/FilmWin.lean), strictly exceeding the $255 / 10^7$
($25.5 / 10^6$) local tariff proved in [StarTariff](../QXY/StarTariff.lean)
and [StarPrices](../QXY/StarPrices.lean).

For the warmer spin thresholds $S \ge 500$ ($\beta J \ge 8/5$) and $S \ge 700$
($\beta J \ge 1$), [TwoWidths](../QXY/TwoWidths.lean) verifies the two-width
Poisson certificates for $0 \le j \le 48$ in ten groups,
[WidthBounds](../QXY/WidthBounds.lean) encloses the two logarithmic widths by
rationals, and [Distant](../QXY/Distant.lean) together with
[UniformShare](../QXY/UniformShare.lean) bounds the narrow component across
all real tilts. Endpoint magnetizations are handled by the five certified
intervals in [MeterRows](../QXY/MeterRows.lean). This branch is checked
independently of the seventeen-interval spin-196 certificate.

## 4. Explicit well center for the Bose–Hubbard model

Writing the short-slab duration as $\tau = t_0 / \nu$,
[`denseClocks`](../QXY/BoseClocks.lean#L43) in
[BoseClocks](../QXY/BoseClocks.lean) fixes the explicit dyadic clock
parameters

$$
t_0 = 2^{1087}, \qquad
K = 2^{1125}, \qquad
\xi = 2^{-2173}, \qquad
\varepsilon = 2^{-4423}, \qquad
T = 2^{4436},
$$

where $t_0$ and $T$ are internal clock parameters (the microscopic hopping
remains $t = 1$ throughout). [Filling](../QXY/Filling.lean) sets
$r = 32(T + 1)$ and $f = \xi / (64 + 16 t_0 r)$. Alongside the clock condition
`Ample`, [`Stable`](../QXY/Filling.lean#L81) requires

$$
10^{10} \le \nu, \qquad
t_0 \le \nu, \qquad
32 r \le f \nu, \qquad
8 K \le t_0 f^2 \nu.
$$

In [BoseCenter](../QXY/BoseCenter.lean), `fixed_stable` verifies all four
inequalities simultaneously for every $\nu \ge 2^{15456}$ by exact integer and
rational arithmetic; no matrix of dimension comparable to $\nu$ is ever
constructed. This bound is a deliberately conservative sufficient condition and
does not estimate a minimal well center.
