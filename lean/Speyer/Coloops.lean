import Speyer.Components

noncomputable section
namespace Speyer
open Matroid Set
open scoped Classical
variable {α : Type} [Finite α] {M : Matroid α} {S T : Set α}

lemma cut_coloops (h : S ⊆ M.coloops) : Cut M S := by
  have hs := h.trans M.coloops_subset_ground
  have hh := rk_con M hs (Subset.rfl : M.E \ S ⊆ M.E \ S)
  rw [contract_eq_delete_of_subset_coloops h,rk_del _ Subset.rfl,diff_union_of_subset hs] at hh
  exact cut_of_le hs (by rw [add_comm,hh];exact le_rfl)

lemma coloop_component {e : α} (he : e ∈ M.coloops) : {e} ∈ components M := by
  have h := singleton_subset_iff.mpr he
  refine mem_components.mpr ⟨h.trans M.coloops_subset_ground,⟨singleton_nonempty _,?_⟩,
    cut_coloops h⟩
  rintro T ht ⟨x,hx⟩ ⟨y,hy,hy'⟩
  have he : x = y := (show x = e from ht hx).trans (show y = e from hy).symm
  exact (hy' (he ▸ hx)).elim

lemma restrict_components (h : Cut M T) (ht : T ⊆ M.E) :
    S ∈ components (M ↾ T) ↔ S ∈ components M ∧ S ⊆ T := by
  rw [mem_components,mem_components,restrict_ground_eq]
  constructor
  · rintro ⟨hs,hc,ha⟩
    rw [restrict_restrict_eq _ hs] at hc
    exact ⟨⟨hs.trans ht,hc,h.subcut ha hs⟩,hs⟩
  · rintro ⟨⟨_,hc,ha⟩,hs⟩
    rw [restrict_restrict_eq _ hs]
    exact ⟨hs,hc,ha.minor (restrict_minor M ht)⟩

lemma count_delete_coloops (h : T ⊆ M.coloops) : c (M ＼ T) + T.ncard = c M := by
  let L := T.toFinite.toFinset.image (fun e => ({e} : Set α))
  have hl : L.card = T.ncard := by
    rw [ncard_eq_toFinset_card T]
    exact Finset.card_image_of_injective _ (fun x y he => by simpa using he)
  have he (S : Set α) :
      S ∈ components (M ＼ T) ↔ S ∈ components M ∧ S ⊆ M.E \ T := by
    rw [delete_eq_restrict,restrict_components (cut_coloops h).compl diff_subset]
  have hu : components M = components (M ＼ T) ∪ L := by
    ext S
    rw [Finset.mem_union,he]
    constructor
    · intro hs
      by_cases ht : S ⊆ M.E \ T
      · exact Or.inl ⟨hs,ht⟩
      obtain ⟨x,hx,hx'⟩ := not_subset.mp ht
      have hh : x ∈ T := by_contra fun hn => hx' ⟨(mem_components.mp hs).1 hx,hn⟩
      have hc := coloop_component (h hh)
      have hh' : {x} = S := (component_subset hc hs ⟨x,rfl,hx⟩).antisymm
        (component_subset hs hc ⟨x,hx,rfl⟩)
      exact Or.inr (Finset.mem_image.mpr ⟨x,T.toFinite.mem_toFinset.mpr hh,hh'⟩)
    · rintro (⟨hs,_⟩|hs)
      · exact hs
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hs
      exact coloop_component (h (T.toFinite.mem_toFinset.mp hx))
  have hd : Disjoint (components (M ＼ T)) L := by
    refine Finset.disjoint_left.mpr fun S hs hh => ?_
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hh
    exact (((he _).mp hs).2 (mem_singleton x)).2 (T.toFinite.mem_toFinset.mp hx)
  rw [c,c,hu,Finset.card_union_of_disjoint hd,hl]

omit [Finite α] in
lemma clean_delete_coloops (h : M.Loopless) : Clean (M ＼ M.coloops) := by
  constructor
  · exact ⟨by rw [delete_loops_eq,h.loops_eq_empty,empty_diff]⟩
  · exact ⟨by rw [dual_loops,← contract_eq_delete_of_subset_coloops
      (Subset.rfl : M.coloops ⊆ M.coloops),contract_coloops_eq,diff_self]⟩

lemma coloops_lt (h : rank M < M.E.ncard) : M.coloops.ncard < c M := by
  have hh := count_delete_coloops (Subset.rfl : M.coloops ⊆ M.coloops)
  obtain ⟨B,hb⟩ := M.exists_isBase
  have hx := ncard_le_ncard hb.coloops_subset
  have hr : rank M = B.ncard := rk_basis (isBasis_ground_iff.mpr hb)
  have he := ncard_diff_add_ncard_of_subset M.coloops_subset_ground
  have := count_pos (M := M ＼ M.coloops)
    (show (M.E \ M.coloops).Nonempty from (ncard_pos).mp (by omega))
  omega

lemma eq_empty_of_rk_zero (h : M.Loopless) (hs : S ⊆ M.E) (hz : rk M S = 0) : S = ∅ := by
  apply eq_empty_of_forall_notMem
  intro e he
  have hh := rk_mono M (singleton_subset_iff.mpr he)
  have h₁ : rk M {e} = 1 := by rw [rk,eRk_singleton_eq (hs he)]; rfl
  omega

lemma Subdivision.interior_of_clean {r : ℕ} (u : Uniform M r) (hr : r ≤ M.E.ncard)
    {s : Subdivision M} {Q} (hq : Q ∈ s.cells) (hc : Clean Q) : Q ∈ s.interior := by
  have hg := s.ground _ hq
  have ht := s.sameRank _ hq
  have hr' : rank M = r := (u _ Subset.rfl).trans (min_eq_right hr)
  refine Finset.mem_filter.mpr ⟨hq, fun S hs ha he => ?_⟩
  rw [u _ hs] at he
  rcases min_choice S.ncard r with h|h
  · have hh := rk_dual Q (hs.trans hg.symm.subset)
    have hz : rk Q✶ S = 0 := by omega
    rw [eq_empty_of_rk_zero hc.2 (hs.trans hg.symm.subset) hz];simp [rank]
  · have hz : rk Q (Q.E \ S) = 0 := by omega
    have hh := eq_empty_of_rk_zero hc.1 diff_subset hz
    rw [hg] at hh
    rw [hs.antisymm (diff_eq_empty.mp hh)];simp [rank]

end Speyer
