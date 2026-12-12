# Speyer’s polynomial and tropical face bounds in Lean 4

This project proves **conditional versions of Theorems A, B and C** of
*Pointed chambers, Speyer’s polynomial and the tropical f-vector conjecture*.
The statements quantify over a finite label type, a polynomial function
`g` on Mathlib matroids, a mixed polynomial `D`, and three explicit
classical inputs. Instantiating those inputs for Speyer’s invariant
remains open in this repository.

## Verify the project

Use Lean and Mathlib v4.28.0 with the supplied manifest. From the repository root run

```sh
scripts/release.sh
```

The script verifies the pins and warning policy, scans the Lean sources for
proof holes and local postulates, runs `lake build`, then runs
`lake env lean -DwarningAsError=true Checks.lean`.
[Checks.lean](Checks.lean) checks that the library imports every source
module under `Speyer/`. It collects the transitive kernel dependencies of
**every declaration** in those modules and the root module, including
private helpers. The only permitted dependencies of axiom type are
`propext`, `Classical.choice` and `Quot.sound`. It also prints individual
reports for the main results and checks small values of the factorial bound.
Explicit theorem hypotheses remain visible in the types even when this audit passes.

## Read the statements

Start with [Statement.lean](Speyer/Statement.lean),
[Goals.lean](Speyer/Goals.lean) and [Definitions.lean](Speyer/Definitions.lean).
Importing `Speyer` exposes all the results.

| Declaration | Conclusion |
| --- | --- |
| `Speyer.TheoremA` | Every coefficient of `g M` is nonnegative, including for disconnected and empty matroids. |
| `Speyer.TheoremC` | For connected `M` and connected minor `K` on at least two elements, `g M - g K` is `X * (1 + X)` times a polynomial over the naturals. |
| `Speyer.TheoremB` | For a subdivision of the rank `r` uniform matroid with `0 < r < n`, `FaceBounds` gives all individual bounds, the alternating refinement, and both equivalences for equality. |
| `Speyer.total_faces` | For `1 ≤ i ≤ r < n`, the number of loopless cells with `i` components is at most `choose (n-i-1) (r-i) * choose (2*n-r-1) (i-1)`. |

`HasNonnegativeQuotient p q` means that some `h : Polynomial ℕ` satisfies
`p = q * h.map (Nat.castRingHom ℤ)`. This records integrality as well as signs.
In B the numerator is the deficit polynomial with coefficients
`B r n i - s.f i` in the integers. The denominator is `X * (1 + X)`.
Equality in every bound is equivalent to equality at index 1, which in
turn is equivalent to every maximal cell being series-parallel.

Ground sets are explicit subsets of the ambient type, including after
deletion and contraction. A subdivision is a finite face-to-face cover of
the convex hull of basis indicators, closed under exposed matroid faces.
It may be nonregular. We use the combinatorial dimension convention
`n - c Q` and detect relative boundary cells by supporting rank equalities.
The bounded tropical counts are represented by interior cells and the
total counts by loopless cells. The geometric identification with the
dual tropical linear space of a regular subdivision, including its
boundedness criterion, is outside this formalization.

## Proofs in the repository

The finite combinatorics, incidence algebra, and chamber analysis use
Mathlib directly. The linear algebra is a proof about arbitrary finite
real spaces with the specified block and Lefschetz data. The last steps
apply those proofs to the supplied classical inputs.

* [MinorChain](Speyer/MinorChain.lean) proves `connected_minor_chain` with
  the original labels and connected intermediate matroids. It uses rank
  cuts to retain a prescribed minor when a deletion disconnects the
  matroid. [Components](Speyer/Components.lean) gives the connected
  two-element minor and component facts. [Greedy](Speyer/Greedy.lean)
  proves that a component of an exposed face is a minor.
* [Incidence](Speyer/Incidence.lean) proves the Hilbert recurrence, the
  jump identity and the resolvent identity over a commutative ring, with
  denominators cleared. [Paths](Speyer/Paths.lean), [LocalWeights](Speyer/LocalWeights.lean)
  and [FlagSum](Speyer/FlagSum.lean) turn the Möbius formula on intervals
  into the signed refinement expansion. [Characteristic](Speyer/Characteristic.lean)
  identifies the interval formula with the subset sum on the corresponding
  minor and proves that homogenization discards no coefficients.
  [Counts](Speyer/Counts.lean) proves that the formal Hilbert coefficients
  are natural numbers.
* [Flats](Speyer/Flats.lean) constructs the ranked flat lattice and proves
  the strict submodularity gap for `a(S) = |S| · |E ∖ S|`. The same
  formula on each interval gives the polarization of a quotient star.
* [Blocks](Speyer/Blocks.lean), [Arrows](Speyer/Arrows.lean),
  [SignedComplex](Speyer/SignedComplex.lean), [Polarization](Speyer/Polarization.lean)
  and [Grading](Speyer/Grading.lean) construct the two gradings, incidence
  signs and differentials. They prove the weight ratio, both square-zero
  identities and `dδ + δd = L`. [Lefschetz](Speyer/Lefschetz.lean) and
  [PrimitiveHodge](Speyer/PrimitiveHodge.lean) derive the primitive adjoints,
  the primitive identity, exactness and its lift. [Duality](Speyer/Duality.lean)
  and [Concentration](Speyer/Concentration.lean) prove sign reversal and
  concentration. `Bigrading.betti_eq_finrank` identifies the multiplicity
  with the dimension of cycles modulo boundaries. [Euler](Speyer/Euler.lean)
  gives the expansion in `X^p (1+X)^(h-p)` by cancellation in each column.
* [Pointed](Speyer/Pointed.lean) proves a left inverse for the slack
  differentials on each flag by basis exchanges. [Barrier](Speyer/Barrier.lean)
  and [Maxima](Speyer/Maxima.lean) use the sum of log slacks plus a
  positive linear combination of slacks. The strict supporting inequality
  gives uniqueness. Optimality bounds every slack, excluding unbounded
  cells. [ChamberFacts](Speyer/ChamberFacts.lean) proves strict concavity
  and the equivalent selection test with all flag coordinates positive.
  [Generic](Speyer/Generic.lean) chooses the perturbation by finite grid
  avoidance. [Chamber](Speyer/Chamber.lean) groups cells by the
  support of their maximizer, retaining the entire quotient star at once.
* [Mixed](Speyer/Mixed.lean) proves local positivity, the full vertex
  expansion in the same polynomial basis with varying heights, mixed
  positivity and the mixed degree bound. [TheoremAC](Speyer/TheoremAC.lean)
  proves A from the diagonal and also gives a route via C. C uses the graph
  jump, reversal at the specified rank, duality and the connected chain.
  [SeriesParallel](Speyer/SeriesParallel.lean) derives `g M = X` on
  series-parallel matroids. The linear coefficient lower bound follows from C.
* [Excess](Speyer/Excess.lean) proves the product formula for the excess
  and its vanishing criterion. [Purity](Speyer/Purity.lean) derives purity
  for connected ground from the closed cover. [TheoremB](Speyer/TheoremB.lean)
  sums the excess over interior cells and proves simultaneous equality.
  [Induced](Speyer/Induced.lean) constructs subdivisions after fixing
  independent coordinates to one. [TotalFaces](Speyer/TotalFaces.lean)
  groups cells by their exact coloop sets and applies Vandermonde’s identity.

## Remaining classical inputs

[Interfaces.lean](Speyer/Interfaces.lean) is the entry point for all three.
The structures describe what a future construction must supply.

1. **`ChowKahlerData`** supplies finite real models of the interval tensor
   products for each quotient star and both signs of a generic linear form.
   See `StarPair`, `Polarized`, `StarMaps` and `Lefschetz` for the individual
   laws. They include the Feichtner–Yuzvinsky identification of block
   dimensions, unsigned restriction and Gysin maps, commuting squares,
   the two ray-class compositions, the linear relation, degree pairings,
   Poincaré duality, Lefschetz decomposition and the primitive Hodge–Riemann
   metric. The Chow ring and its basis are not constructed here.
2. **`ChamberBridgeData g D`** supplies the specialized BEST and Wang
   zero-cone formula as a common translated sum over bases, the loop
   convention, the diagonal identification with the rank reversal of
   `g`, and the one-element graph-lift difference identity. The toric
   intersection theory and the identification with Speyer’s invariant
   still require independent proofs.
3. **`SubdivisionData g`** supplies vanishing for loops or coloops,
   multiplication over clean components, duality, interior covaluation,
   the uniform evaluation and the implication from linear coefficient
   one to series-parallel for connected matroids of size at least two.
   Here beta is expressed by the linear coefficient. The uniform formula
   is an input even though the two-element evaluation and the factorial
   and Vandermonde identities are checked in Lean.

`GraphLiftData` and `PolynomialLaws` are intermediate records. Their
extra fields are proved in `ChamberBridgeData.toGraphLiftData` and
`SubdivisionData.laws`. No local sign, chamber positivity, connected
minor chain or face bound is an input.
