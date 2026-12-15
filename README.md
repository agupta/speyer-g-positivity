> **This project has moved to [agupta/math/speyer-g-positivity](https://github.com/agupta/math/tree/main/speyer-g-positivity).** Please use that directory for current files and [agupta/math](https://github.com/agupta/math/issues) for new issues. This copy preserves earlier citations and file links.

# Pointed chambers, Speyer's polynomial and the tropical $f$-vector conjecture

Anish Gupta

[Paper (PDF)](speyer-g-positivity.pdf) · [LaTeX](paper/main.tex) · [Lean 4 formalization](lean/) · [Python checks](checks/) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25133033)

This repository contains a preprint proving Speyer's $g$-polynomial positivity conjecture, Speyer's tropical $f$-vector conjecture (with an alternating refinement and simultaneous equality characterization), and a strengthened connected-minor monotonicity inequality for all matroids, together with exact Python verification scripts and a conditional Lean 4 formalization of the new combinatorial, linear-algebraic, and chamber arguments.

## Main results

- **Theorem A ($g$-positivity for all matroids).** For every matroid $M$, Speyer's polynomial $g_M(t)$ has nonnegative integer coefficients.
- **Theorem B (Tropical $f$-vector conjecture, refinement and equality).** For every matroid subdivision of the hypersimplex $\Delta(r,n)$, the interior face numbers $f_i$ satisfy $f_i \le B_i(r,n)$ for all $i$, and in fact
  $$
  \frac{\sum_i (B_i(r,n) - f_i) t^i}{t(1+t)} \in \mathbb{Z}_{\ge 0}[t].
  $$
  Equality in all bounds is equivalent to equality at $i=1$, and holds precisely when all maximal cells are base polytopes of series-parallel matroids.
- **Theorem C (Connected minors).** For any connected minor $K$ of a connected matroid $M$ with $|E(K)| \ge 2$,
  $$
  \frac{g_M(t) - g_K(t)}{t(1+t)} \in \mathbb{Z}_{\ge 0}[t].
  $$

Section 3 proves the required binary and multi-factor Grothendieck-weight product rule directly via diagonal degeneration and bounded-face Euler characteristics (crediting Wang), and Appendix A proves the local positivity inequality directly in matroid Chow rings using Adiprasito–Huh–Katz and the Feichtner–Yuzvinsky / Ferroni–Matherne–Stevens–Vecchi Hilbert formula (adapting Adiprasito–Björner §§9.3–9.4 without relying on the tropical Deligne comparison).

## Lean 4 formalization (conditional on classical interfaces)

The directory [lean/](lean/) formalizes the new proof machinery in Lean 4 (`v4.28.0`) on top of Mathlib across 44 modules under `Speyer/`, with zero `sorry`s, zero `axiom` declarations, warnings treated as errors, and kernel dependencies restricted exclusively to `propext`, `Classical.choice`, and `Quot.sound`.

- **Unconditionally proved from Mathlib:** connected minor chains (`MinorChain.lean`), the flat-interval incidence-algebra identity Lemma A.1 (`Incidence.lean`, `Paths.lean`, `FlagSum.lean`, `Characteristic.lean`, `Counts.lean`), strict submodularity of $a(S)=|S|\cdot|E\setminus S|$ (`Flats.lean`), the signed Chow complex, $d^2=\delta^2=0$, $d\delta+\delta d=L$, primitive Hodge exactness and concentration (`SignedComplex.lean`, `Lefschetz.lean`, `PrimitiveHodge.lean`, `Concentration.lean`, `Euler.lean`), the pointed-chamber log-barrier and quotient-star grouping of Theorem 2.1 (`Pointed.lean`, `Barrier.lean`, `Maxima.lean`, `Generic.lean`, `Chamber.lean`), and the deductions of Theorems A, B, and C including the alternating refinement, simultaneous series-parallel equality, and total-face Vandermonde corollary (`TheoremAC.lean`, `Excess.lean`, `TheoremB.lean`, `TotalFaces.lean`).
- **Explicitly parameterized classical inputs ([lean/Speyer/Interfaces.lean](lean/Speyer/Interfaces.lean)):** The three external classical foundations not yet built in Mathlib — `ChowKahlerData` (AHK Kähler package + FY Hilbert dimensions), `ChamberBridgeData` (BEST/Wang zero-cone chamber formula and graph-lift identity), and `SubdivisionData` (covaluativity, uniform value, and $\beta=1 \Rightarrow$ series-parallel) — are passed explicitly as Lean `structure` hypotheses rather than hidden axioms. Instantiating those three structures for Speyer's invariant remains open. See [lean/README.md](lean/README.md) for the full module guide.

To verify locally:

```sh
cd lean
lake exe cache get Mathlib.Algebra.Polynomial.Reverse Mathlib.Algebra.Ring.GeomSum Mathlib.Analysis.Convex.Hull Mathlib.Analysis.Convex.Topology Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional Mathlib.Analysis.SpecialFunctions.Log.Deriv Mathlib.Combinatorics.Enumerative.IncidenceAlgebra Mathlib.Combinatorics.Matroid.Constructions Mathlib.Combinatorics.Matroid.Minor.Order Mathlib.Combinatorics.Matroid.Rank.ENat Mathlib.Combinatorics.Matroid.Sum Mathlib.Data.Nat.Choose.Vandermonde Mathlib.Data.Real.Basic Mathlib.Tactic.Abel Mathlib.Tactic.Linarith Mathlib.Tactic.Module Mathlib.Tactic.Ring
bash scripts/release.sh
```

## Exact Python checks

The directory [checks/](checks/) contains standalone exact-arithmetic scripts (zero floating-point tolerance) testing mixed Chow/chamber identities, local indices, connected minors, rounded twists, and non-realizable matroids (including Fano, non-Fano, and Vámos):

```sh
cd checks
python3 -B chambers.py --extended
python3 -B rounded.py --extended
python3 -B speyer.py --extended
```

## Building the paper

```sh
make          # builds paper/main.pdf
make check    # builds paper/main.pdf and checks main.log for any warnings or box errors
make snapshot # updates speyer-g-positivity.pdf
make arxiv    # creates arxiv.tar.gz
```

## AI disclosure

The proof strategy, the manuscript, the computational verification scripts and the accompanying conditional Lean 4 formalization were largely generated by large language models under the author's problem selection, direction and verification workflow rather than discovered or written by hand. The Lean 4 kernel checks the new combinatorial, incidence-algebra, signed-complex, chamber-grouping and face-bound arguments modulo the three explicit classical interfaces in `lean/Speyer/Interfaces.lean`; the classical foundations and the geometric applications in Section 7 have not been formalized in Lean or verified by hand line by line. Independent scrutiny of the manuscript, the external dependencies and the Lean interfaces is welcome.

## Citation

```bibtex
@misc{GuptaPointedChambers,
  author = {Gupta, Anish},
  title  = {Pointed chambers, Speyer's polynomial and the tropical $f$-vector conjecture},
  year   = {2026},
  doi    = {10.5281/zenodo.25133033},
  url    = {https://github.com/agupta/speyer-g-positivity}
}
```

## License

The manuscript (`paper/`, `speyer-g-positivity.pdf`) is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean 4 formalization (`lean/`), verification scripts (`checks/`) and build scripts are licensed under the [Apache License 2.0](lean/LICENSE).
