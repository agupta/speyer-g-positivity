import Speyer.Definitions

noncomputable section
namespace Speyer
open Matroid Set
variable {α : Type} [Finite α] {M N : Matroid α} {S T U V : Set α} {e : α}

lemma rk_fin (M : Matroid α) (S : Set α) : M.eRk S ≠ ⊤ :=
  eRk_ne_top_iff.mpr (M.isRkFinite_of_finite S.toFinite)

lemma rk_mono (M : Matroid α) (h : S ⊆ T) : rk M S ≤ rk M T :=
  ENat.toNat_le_toNat (M.eRk_mono h) (rk_fin _ _)

lemma rk_submod (M : Matroid α) (S T : Set α) :
    rk M (S ∩ T) + rk M (S ∪ T) ≤ rk M S + rk M T := by
  unfold rk
  rw [← ENat.toNat_add (rk_fin _ _) (rk_fin _ _), ← ENat.toNat_add (rk_fin _ _) (rk_fin _ _)]
  exact ENat.toNat_le_toNat (M.eRk_inter_add_eRk_union_le S T)
    (WithTop.add_ne_top.mpr ⟨rk_fin _ _, rk_fin _ _⟩)

lemma rk_subadd (M : Matroid α) (S T : Set α) : rk M (S ∪ T) ≤ rk M S + rk M T :=
  (Nat.le_add_left _ _).trans (rk_submod M S T)

omit [Finite α] in
@[simp] lemma rk_empty (M : Matroid α) : rk M ∅ = 0 := by simp [rk]

omit [Finite α] in
lemma rk_singleton (M : Matroid α) (e : α) : rk M {e} ≤ 1 := by
  simpa using ENat.toNat_le_toNat (M.eRk_singleton_le e) (by simp)

omit [Finite α] in
lemma rk_rest (M : Matroid α) (h : S ⊆ T) : rk (M ↾ T) S = rk M S := by
  rw [rk, M.restrict_eRk_eq h]; rfl

omit [Finite α] in
lemma rk_del (M : Matroid α) (h : S ⊆ M.E \ T) : rk (M ＼ T) S = rk M S :=
  rk_rest M h

omit [Finite α] in
lemma rk_basis {I} (h : M.IsBasis I S) : rk M S = I.ncard := by
  rw [rk, h.eRk_eq_encard]; rfl

lemma rk_con (M : Matroid α) (h : T ⊆ M.E) (hS : S ⊆ M.E \ T) :
    rk (M ／ T) S + rk M T = rk M (S ∪ T) := by
  obtain ⟨I, J, hi, hj, hij⟩ :=
    M.exists_isBasis_subset_isBasis (show T ⊆ S ∪ T from subset_union_right)
      (union_subset (hS.trans diff_subset) h)
  have hc := hj.contract_isBasis hi (show M.Indep (J \ T ∪ I) from
    hj.indep.subset (union_subset diff_subset hij))
  rw [show (S ∪ T) \ T = S by tauto_set] at hc
  have he : J \ T = J \ I := by
    have hh := hi.eq_of_subset_indep (hj.indep.inter_right T) (subset_inter hij hi.subset)
      inter_subset_right
    tauto_set
  rw [rk_basis hc, rk_basis hi, rk_basis hj, he, ncard_diff_add_ncard_of_subset hij]

lemma rk_dual (M : Matroid α) (h : S ⊆ M.E) :
    rk M✶ S + rank M = rk M (M.E \ S) + S.ncard := by
  have hh := congrArg ENat.toNat (M.eRk_dual_add_eRank S h)
  rw [← M.eRk_ground, ENat.toNat_add (rk_fin _ _) (rk_fin _ _),
    ENat.toNat_add (rk_fin _ _) (encard_ne_top_iff.mpr S.toFinite)] at hh
  exact hh

lemma rank_dual (M : Matroid α) : rank M✶ + rank M = M.E.ncard := by
  simpa [rank, dual_ground] using rk_dual M (Subset.rfl : M.E ⊆ M.E)

lemma Connected.dual (h : Connected M) : Connected M✶ := by
  refine ⟨h.1, fun S hS hs ht => ?_⟩
  rw [dual_ground] at hS ht ⊢
  have h₁ := rk_dual M hS
  have h₂ := rk_dual M (diff_subset : M.E \ S ⊆ M.E)
  rw [diff_diff_cancel_left hS] at h₂
  have := rank_dual M
  have := ncard_diff_add_ncard_of_subset hS
  have := h.2 S hS hs ht
  omega

lemma Connected.drop (h : Connected M) (he : e ∈ M.E) (hn : (M.E \ {e}).Nonempty) :
    rk M {e} = 1 ∧ rk M (M.E \ {e}) = rank M := by
  have := h.2 {e} (singleton_subset_iff.mpr he) (singleton_nonempty _) hn
  have := rk_singleton M e
  have : rk M (M.E \ {e}) ≤ rank M := rk_mono M diff_subset
  omega

lemma Connected.loopless (h : Connected M) (hn : 2 ≤ M.E.ncard) : M.Loopless := by
  refine ⟨eq_empty_of_forall_notMem fun e he => ?_⟩
  have hl : M.IsLoop e := he
  have hE := hl.mem_ground
  have ht := ncard_diff_singleton_add_one hE
  have hr := (h.drop hE ((ncard_pos).mp (by omega))).1
  simp [rk, hl.eRk_eq] at hr

omit [Finite α] in
lemma restrict_minor (M : Matroid α) (h : S ⊆ M.E) : M ↾ S ≤m M :=
  ⟨∅, M.E \ S, by rw [contract_empty, delete_eq_restrict, diff_diff_cancel_left h]⟩

omit [Finite α] in
lemma minor_dual (h : N ≤m M) : N✶ ≤m M✶ := by
  obtain ⟨C,D,_,_,hd,rfl⟩ := h.exists_eq_contract_delete_disjoint
  rw [dual_contract_delete, ← contract_delete_comm _ hd.symm]
  exact contract_delete_isMinor ..

lemma ext_rk (h : M.E = N.E) (hh : ∀ X ⊆ M.E, rk M X = rk N X) : M = N := by
  refine ext_indep h fun I hi => ?_
  rw [indep_iff_eRk_eq_encard_of_finite I.toFinite, indep_iff_eRk_eq_encard_of_finite I.toFinite,
    show M.eRk I = N.eRk I by
      simpa only [rk, ENat.coe_toNat (rk_fin _ _)] using congrArg (Nat.cast : ℕ → ℕ∞) (hh I hi)]

end Speyer
