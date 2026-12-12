import Mathlib.Combinatorics.Matroid.Minor.Order
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Ring

/-! All minors retain their original labels. In particular the size of a matroid
is the cardinality of its ground set, which may be smaller than the ambient type. -/

noncomputable section
open Matroid Polynomial
open scoped Classical
namespace Speyer

def HasNonnegativeQuotient (p q : ℤ[X]) : Prop :=
  ∃ h : ℕ[X], p = q * h.map (Nat.castRingHom ℤ)

def B (r n i : ℕ) : ℕ :=
  if 1 ≤ i ∧ i ≤ r ∧ i ≤ n - r then
    (n - i - 1).factorial / ((r - i).factorial * (n - r - i).factorial * (i - 1).factorial)
  else 0

def uniformPoly (r n : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range (n+1), (B r n i : ℤ[X]) * X ^ i

variable {α : Type} [Finite α]

def rk (M : Matroid α) (S : Set α) := (M.eRk S).toNat
def rank (M : Matroid α) := rk M M.E

/-- Connectivity by strict subadditivity across every nontrivial cut. -/
def Connected (M : Matroid α) : Prop :=
  M.E.Nonempty ∧ ∀ S ⊆ M.E, S.Nonempty → (M.E \ S).Nonempty →
    rank M < rk M S + rk M (M.E \ S)

def components (M : Matroid α) : Finset (Set α) :=
  {S | S ⊆ M.E ∧ Connected (M ↾ S) ∧ rk M S + rk M (M.E \ S) = rank M}.toFinite.toFinset

def c (M : Matroid α) := (components M).card
def Clean (M : Matroid α) : Prop := M.Loopless ∧ M✶.Loopless

def Uniform (M : Matroid α) (r : ℕ) : Prop :=
  ∀ S ⊆ M.E, rk M S = min S.ncard r

/-- On a connected two-element ground the only possibility is a parallel pair. -/
inductive SeriesParallel : Matroid α → Prop
  | pair (M) : Connected M → M.E.ncard = 2 → SeriesParallel M
  | parallel (M : Matroid α) (e f : α) : e ≠ f → M.IsCircuit {e,f} →
      SeriesParallel (M ＼ {e}) → SeriesParallel M
  | series (M : Matroid α) (e f : α) : e ≠ f → M✶.IsCircuit {e,f} →
      SeriesParallel (M ／ {e}) → SeriesParallel M

def interval (M : Matroid α) (F G : Set α) := (M ↾ G) ／ F

def IsFlag (M : Matroid α) (s : Finset (Set α)) : Prop :=
  (∀ F ∈ s, M.IsFlat F ∧ F.Nonempty ∧ F ≠ M.E) ∧
  ∀ F ∈ s, ∀ G ∈ s, F ⊆ G ∨ G ⊆ F

def GreedyBase (M : Matroid α) (s : Finset (Set α)) (I : Set α) : Prop :=
  M.IsBase I ∧ ∀ F ∈ s, (I ∩ F).ncard = rk M F

def bases (M : Matroid α) := {I | M.IsBase I}.toFinite.toFinset

def basePolytope (M : Matroid α) : Set (α → ℝ) :=
  convexHull ℝ ((fun I : Set α => I.indicator (fun _ => (1 : ℝ))) '' {I | M.IsBase I})

/-- An exposed face, specified by its maximizing bases. -/
def Face (Q P : Matroid α) : Prop :=
  Q.E = P.E ∧ ∃ w : α → ℝ, ∀ I, Q.IsBase I ↔ P.IsBase I ∧
    ∀ J, P.IsBase J → ∑ e ∈ J.toFinite.toFinset, w e ≤ ∑ e ∈ I.toFinite.toFinset, w e

/-- A face-to-face polyhedral subdivision including all boundary cells. -/
structure Subdivision (M : Matroid α) where
  cells : Finset (Matroid α)
  ground : ∀ Q ∈ cells, Q.E = M.E
  sameRank : ∀ Q ∈ cells, rank Q = rank M
  cover : ⋃ Q ∈ cells, basePolytope Q = basePolytope M
  closed : ∀ P ∈ cells, ∀ Q, Face Q P → Q ∈ cells
  meets : ∀ P ∈ cells, ∀ Q ∈ cells, (basePolytope P ∩ basePolytope Q).Nonempty →
    ∃ R ∈ cells, Face R P ∧ Face R Q ∧ basePolytope P ∩ basePolytope Q = basePolytope R

namespace Subdivision
variable {M : Matroid α} (s : Subdivision M)

def dimension (Q : Matroid α) := Q.E.ncard - c Q

/-- A cell is on the relative boundary precisely when it is contained
in a proper supporting face x(S) = r_M(S). The first equality says
that every basis of Q has exactly r_Q(S) entries in S. -/
def interior := s.cells.filter fun Q =>
  ∀ S ⊆ M.E, rk Q S + rk Q (Q.E \ S) = rank Q → rk Q S = rk M S →
    rk M S + rk M (M.E \ S) = rank M

def maximal := s.cells.filter fun P => c P = c M

def f (i : ℕ) := (s.interior.filter fun Q => c Q = i).card

def facePoly : ℤ[X] := ∑ Q ∈ s.interior, X ^ c Q

def deficits (r : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range (M.E.ncard + 1), ((B r M.E.ncard i : ℤ[X]) - (s.f i : ℤ[X])) * X ^ i

end Subdivision
end Speyer
