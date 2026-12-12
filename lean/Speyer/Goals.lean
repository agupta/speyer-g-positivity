import Speyer.Definitions

noncomputable section
namespace Speyer
open Matroid Polynomial
variable {α : Type} [Finite α]

def Positive (g : Matroid α → ℤ[X]) : Prop :=
  ∀ M, HasNonnegativeQuotient (g M) 1

def MinorMonotone (g : Matroid α → ℤ[X]) : Prop :=
  ∀ M K, Connected M → Connected K → K ≤m M → 2 ≤ K.E.ncard →
    HasNonnegativeQuotient (g M - g K) (X * (1 + X))

/-- The four conclusions for arbitrary, possibly nonregular, subdivisions. -/
structure FaceBounds {M : Matroid α} (s : Subdivision M) (r : ℕ) : Prop where
  bound : ∀ i, s.f i ≤ B r M.E.ncard i
  alternating : HasNonnegativeQuotient (s.deficits r) (X * (1 + X))
  simultaneous : (∀ i, s.f i = B r M.E.ncard i) ↔ s.f 1 = B r M.E.ncard 1
  equality : s.f 1 = B r M.E.ncard 1 ↔ ∀ P ∈ s.maximal, SeriesParallel P

def MixedPositive (D : Matroid α → Matroid α → ℤ[X]) : Prop :=
  ∀ A N, A.E = N.E → A.Loopless → Connected N → 2 ≤ N.E.ncard →
    HasNonnegativeQuotient (D A N) 1

end Speyer
