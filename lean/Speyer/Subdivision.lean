import Speyer.Greedy
import Speyer.Goals

noncomputable section
namespace Speyer
open Polynomial Matroid Set
open scoped Classical
variable {α : Type} [Finite α] {M Q : Matroid α} {r : ℕ}

lemma uniform_coeff (r n i : ℕ) : (uniformPoly r n).coeff i = B r n i := by
  simp only [uniformPoly,finset_sum_coeff,coeff_natCast_mul,coeff_X_pow,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq, Finset.mem_range]
  split
  · rfl
  · simp [B, show ¬ i ≤ n - r by omega]

omit [Finite α] in
lemma Connected.split (h : Connected M) {S} (hs : S ⊆ M.E)
    (ha : rk M S + rk M (M.E \ S) = rank M) : S = ∅ ∨ S = M.E := by
  rcases S.eq_empty_or_nonempty with hS|hS
  · exact Or.inl hS
  exact Or.inr (hs.antisymm (by_contra fun ht =>
    (h.2 _ hs hS (diff_nonempty.mpr ht)).ne ha.symm))

lemma singleton_bound (M : Matroid α) {e} (he : e ∈ M.E) :
    rank M ≤ rk M {e} + rk M (M.E \ {e}) := by
  simpa [rank, union_diff_cancel (singleton_subset_iff.mpr he)]
    using rk_subadd M {e} (M.E \ {e})

namespace Subdivision
variable {s : Subdivision M}

lemma in_cells (h : Q ∈ s.interior) : Q ∈ s.cells := (Finset.mem_filter.mp h).1

lemma max_connected (h : Connected M) (hq : Q ∈ s.maximal) : Connected Q :=
  connected_of_count ((Finset.mem_filter.mp hq).2.trans h.count)

lemma max_interior (h : Connected M) (hq : Q ∈ s.maximal) : Q ∈ s.interior := by
  have he := (Finset.mem_filter.mp hq).1
  refine Finset.mem_filter.mpr ⟨he, fun S hs ha _ => ?_⟩
  have hg := s.ground _ he
  rcases (max_connected h hq).split (hs.trans hg.symm.subset) ha with rfl|rfl
  · simp [rank]
  · simp [rank,hg]

lemma interior_clean (h : Connected M) (hn : 2 ≤ M.E.ncard) (hq : Q ∈ s.interior) :
    Clean Q := by
  have hg := s.ground _ (in_cells hq)
  have hr := s.sameRank _ (in_cells hq)
  have hi := (Finset.mem_filter.mp hq).2
  have aux (e : α) (he : e ∈ Q.E) :
      rk Q {e} ≠ 0 ∧ rk Q (Q.E \ {e}) + 1 ≠ rank Q := by
    have hE := hg.subset he
    have := ncard_diff_singleton_add_one hE
    have hT : (M.E \ {e}).Nonempty := (ncard_pos).mp (by omega)
    have h₁ := singleton_bound Q he
    have h₂ : rk Q (Q.E \ {e}) ≤ rank Q := rk_mono Q diff_subset
    have h₃ := rk_singleton Q e
    have ⟨hu,hv⟩ := h.drop hE hT
    have hs := singleton_subset_iff.mpr hE
    constructor
    · intro hz
      have hh := hi (M.E \ {e}) diff_subset (by
        rw [← hg,diff_diff_cancel_left (singleton_subset_iff.mpr he)]; omega)
        (by rw [hv,← hg]; omega)
      rw [diff_diff_cancel_left hs] at hh
      exact (h.2 {e} hs (singleton_nonempty _) hT).ne (by omega)
    · intro hz
      have hh := hi {e} hs (by omega) (by omega)
      exact (h.2 {e} hs (singleton_nonempty _) hT).ne hh.symm
  constructor
  · apply loopless_iff_forall_not_isLoop.mpr
    intro e he hl
    exact (aux e he).1 (by simp [rk, hl.eRk_eq])
  · apply loopless_iff_forall_not_isLoop.mpr
    intro e he hl
    apply (aux e he).2
    have hh := rk_dual Q (singleton_subset_iff.mpr he)
    have hz : rk Q✶ {e} = 0 := by simp [rk, hl.eRk_eq]
    rw [hz,zero_add,ncard_singleton] at hh
    exact hh.symm

lemma face_coeff (s : Subdivision M) (i : ℕ) : s.facePoly.coeff i = s.f i := by
  simp only [facePoly,finset_sum_coeff,coeff_X_pow,eq_comm (a := i),Finset.sum_boole,f]

lemma deficits_eq (s : Subdivision M) (r : ℕ) :
    s.deficits r = uniformPoly r M.E.ncard - s.facePoly := by
  unfold deficits
  simp only [sub_mul,Finset.sum_sub_distrib]
  unfold uniformPoly
  congr 1
  ext i
  rw [face_coeff]
  simp only [finset_sum_coeff,coeff_natCast_mul,coeff_X_pow,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  split
  · rfl
  · have hh : s.f i = 0 := by
      apply Finset.card_eq_zero.mpr
      refine Finset.eq_empty_iff_forall_notMem.mpr fun Q hq => ?_
      obtain ⟨hQ,hc⟩ := Finset.mem_filter.mp hq
      have := count_le Q
      rw [s.ground Q (in_cells hQ)] at this
      omega
    simp [hh]
end Subdivision
end Speyer
