import Speyer.Pointed
import Speyer.Counts
import Speyer.Duality

/-! Classical input. The polynomial and mixed invariant are functions supplied
by the caller. No positivity or monotonicity is required of either function. -/
noncomputable section
namespace Speyer
open Polynomial Matroid
open scoped Classical

/-- An existentially supplied finite real space, with the primitive metric
extended to the whole space. -/
structure RealModel where
  V : Type
  [normed : NormedAddCommGroup V]
  [inner : InnerProductSpace ℝ V]
  [finite : FiniteDimensional ℝ V]

attribute [instance] RealModel.normed RealModel.inner RealModel.finite

variable {α : Type} [Finite α]

def Z (g : Matroid α → ℤ[X]) (M : Matroid α) := (g M).reflect (rank M)

/-- BEST identification and graph projection. -/
structure GraphProjection (g : Matroid α → ℤ[X]) (D : Matroid α → Matroid α → ℤ[X]) : Prop where
  loops : ∀ A N, ¬ A.Loopless → D A N = 0
  diagonal : ∀ M, Connected M → 2 ≤ M.E.ncard → Z g M = D M M
  jump : ∀ M e, e ∈ M.E → Connected M → Connected (M ＼ {e}) → 2 ≤ (M ＼ {e}).E.ncard →
    Z g M - Z g (M ＼ {e}) = (1 + X) * D (M ／ {e}) (M ＼ {e})

/-- The extra field is proved from the flat formula in Mixed. -/
structure GraphLiftData (g : Matroid α → ℤ[X]) (D : Matroid α → Matroid α → ℤ[X])
    : Prop extends GraphProjection g D where
  degree : ∀ A N, A.E = N.E → Connected N → 2 ≤ N.E.ncard → (D A N).natDegree ≤ rank A - 1

/-- The classical normalization, multiplicativity, covaluation, and beta inputs.
The beta invariant is taken in its linear-coefficient description. -/
structure SubdivisionData (g : Matroid α → ℤ[X]) : Prop where
  vanishes : ∀ M, ¬ Clean M → g M = 0
  product : ∀ M, Clean M → g M = ∏ S ∈ components M, g (M ↾ S)
  dual : ∀ M, g M✶ = g M
  covaluative : ∀ M (s : Subdivision M), g M = ∑ Q ∈ s.interior, g Q
  uniform : ∀ M r, Uniform M r → 0 < r → r < M.E.ncard → g M = uniformPoly r M.E.ncard
  classify : ∀ M, Connected M → 2 ≤ M.E.ncard → (g M).coeff 1 = 1 → SeriesParallel M

/-- Derived normalization, packaged to keep the combinatorial reductions independent. -/
structure PolynomialLaws (g : Matroid α → ℤ[X]) : Prop extends SubdivisionData g where
  seriesParallel : ∀ M, SeriesParallel M → g M = X

def rayValues {A : Matroid α} (ℓ : (α → ℝ) →ₗ[ℝ] ℝ) (i : Flat A) := ℓ (ray i.val)

/-- AHK for interval tensor products, star restriction/Gysin and
Feichtner–Yuzvinsky dimensions. The weights on each block use the single
cardinality polarization. The dimensions are supplied before signs. -/
structure ChowKahlerData (α : Type) [Finite α] : Prop where
  stars : ∀ (A : Matroid α), A.Loopless → A.E.Nonempty →
    ∀ s ∈ (flats A).fan,
    ∀ ℓ : (α → ℝ) →ₗ[ℝ] ℝ, ℓ (ray A.E) = 0 →
      (∀ i ∈ s, rayValues ℓ i = 0) →
      (∀ i ∉ s, insert i s ∈ (flats A).fan → rayValues ℓ i ≠ 0) →
      ∀ t : ℝ, 0 < t → Preserves (blockClass A s) (rayValues ℓ) t →
        Preserves (blockClass A s) (-(rayValues ℓ)) t →
        ∃ W : RealModel, Nonempty (StarPair W.V (starFan (flats A).fan s) ((flats A).count s)
          (rank A-1-s.card) (blockClass A s) (rayValues ℓ) t)

/-- The specialized binary product formula. The same translation is used
for all vertices. Pointedness is expressed on each fine cone by a left
inverse to the slack matrix. No chamber or mixed sign is postulated. -/
structure ChamberBridgeData (g : Matroid α → ℤ[X]) (D : Matroid α → Matroid α → ℤ[X])
    : Prop extends GraphProjection g D where
  chamber : ∀ A N (he : A.E = N.E), A.Loopless → ∀ hn : Connected N, 2 ≤ N.E.ncard →
    ∃ w : α → ℝ,
      D A N = ∑ B : Basis N, (vertex A N B w (hn.pointed he B)).index (rank A-1) (flats A).Q

end Speyer
