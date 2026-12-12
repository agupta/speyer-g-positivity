import Speyer.LocalWeights

/-! The formal Feichtner–Yuzvinsky count is nonnegative before any
identification of this count with the dimensions of Chow groups. -/
noncomputable section
namespace Speyer.RankedInterval
open Polynomial Finset Incidence IncidenceAlgebra
open scoped Classical
variable {F : Type} [PartialOrder F] [DecidableLE F] [LocallyFiniteOrder F]
    (I : RankedInterval F)

omit [LocallyFiniteOrder F] in
lemma jump_nn {a b : F} (h : a < b) : NN (jump I.r (-X : ℤ[X]) a b) := by
  have hh := I.strict h
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show I.r b - I.r a ≠ 0 by omega)
  refine ⟨∑ i ∈ range k, (X : ℕ[X])^(i+1),?_⟩
  simp [jump,h.le,h.ne,hk,sum_range_succ',Polynomial.map_sum]

lemma hilbert_nn (a b : F) : NN (hilbert I.r I.n (-X : ℤ[X]) a b) := by
  by_cases hab : a ≤ b
  · have he := congrArg (fun T : A F => T a b)
      (hilbert_recurrence I.r I.strict I.bound (-X : ℤ[X]))
    simp only [add_apply,mul_apply,zeta_of_le hab] at he
    rw [he]
    apply HasNonnegativeQuotient.add (show NN 1 from ⟨1,by simp⟩)
    apply HasNonnegativeQuotient.sum
    intro i hi
    rcases (mem_Icc.mp hi).1.eq_or_lt with rfl|hl
    · rw [jump_diag,zero_mul]; exact HasNonnegativeQuotient.zero _
    exact (I.jump_nn hl).mul (hilbert_nn i b)
  · rw [apply_eq_zero_of_not_le hab]; exact HasNonnegativeQuotient.zero _
termination_by I.n - I.r a
decreasing_by have := I.strict hl; have := I.bound i;omega

lemma H_nn (a b : F) : NN (I.H a b) := by
  by_cases he : a = b
  · subst b; rw [I.h_diag];exact HasNonnegativeQuotient.zero _
  rw [H,sub_apply,one_apply,if_neg he,sub_zero]
  exact I.hilbert_nn _ _

lemma path_nn (a b : F) (s : Finset F) : NN (Paths.path I.H a b s) := by
  rw [Paths.expand]
  apply HasNonnegativeQuotient.add
  · split
    · exact I.H_nn _ _
    · exact HasNonnegativeQuotient.zero _
  apply HasNonnegativeQuotient.sum
  intro i hi
  exact (I.H_nn _ _).mul (path_nn i b (s.erase i))
termination_by s.card
decreasing_by exact card_erase_lt_of_mem hi

def count (s u : Finset F) (k : ℕ) := ((I.hilb (s ∪ u)).coeff k).toNat

lemma hilb_coeff (s u : Finset F) (k : ℕ) :
    (I.hilb (s ∪ u)).coeff k = (I.count s u k : ℤ) := by
  exact (Int.toNat_of_nonneg ((I.path_nn _ _ _).coeff_nonneg k)).symm

end Speyer.RankedInterval
