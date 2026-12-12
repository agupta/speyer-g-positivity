import Speyer.MinorChain

noncomputable section
namespace Speyer
open Matroid Set
open scoped Classical
variable {α : Type} [Finite α] {M : Matroid α} {S T : Set α}

lemma mem_components : S ∈ components M ↔ S ⊆ M.E ∧ Connected (M ↾ S) ∧ Cut M S := by
  rw [components, Finite.mem_toFinset, mem_setOf_eq]
  exact ⟨fun ⟨h,hc,he⟩ => ⟨h,hc,cut_of_le h he.le⟩,
    fun ⟨h,hc,he⟩ => ⟨h,hc,he.full h⟩⟩

lemma Connected.components_eq (h : Connected M) : components M = {M.E} := by
  ext S
  rw [mem_components, Finset.mem_singleton]
  constructor
  · rintro ⟨hs,hc,ha⟩
    refine hs.antisymm (by_contra fun ht => ?_)
    exact (h.2 S hs hc.1 (diff_nonempty.mpr ht)).ne (ha.full hs).symm
  · rintro rfl
    exact ⟨Subset.rfl,by simpa, fun X hx => by
      rw [inter_eq_self_of_subset_left hx, diff_eq_empty.mpr hx, rk_empty, add_zero]⟩

lemma Connected.count (h : Connected M) : c M = 1 := by simp [c,h.components_eq]

omit [Finite α] in
lemma Cut.subcut (ha : Cut M S) (hb : Cut (M ↾ S) T) (ht : T ⊆ S) :
    Cut M T := by
  intro X hx
  have a := ha X hx
  have b := hb (X ∩ S) inter_subset_right
  rw [rk_rest _ (inter_subset_left.trans inter_subset_right),
      rk_rest _ (diff_subset.trans inter_subset_right),rk_rest _ inter_subset_right,
      inter_assoc, inter_eq_self_of_subset_right ht] at b
  have d := ha (X \ T) (diff_subset.trans hx)
  rw [show (X \ T) ∩ S = (X ∩ S) \ T by tauto_set,
      show (X \ T) \ S = X \ S by tauto_set] at d
  omega

lemma component_exists {x : α} (hx : x ∈ M.E) : ∃ S ∈ components M, x ∈ S := by
  let F := {S | S ⊆ M.E ∧ x ∈ S ∧ Cut M S}.toFinite.toFinset
  have hh (S) : S ∈ F ↔ S ⊆ M.E ∧ x ∈ S ∧ Cut M S := Finite.mem_toFinset _
  have hn : F.Nonempty := ⟨M.E,(hh _).mpr ⟨Subset.rfl,hx,fun X h => by
    rw [inter_eq_self_of_subset_left h, diff_eq_empty.mpr h, rk_empty, add_zero]⟩⟩
  obtain ⟨S,hs,hmin⟩ := Finset.exists_min_image F Set.ncard hn
  obtain ⟨he,hx,ha⟩ := (hh _).mp hs
  refine ⟨S,mem_components.mpr ⟨he,?_,ha⟩,hx⟩
  by_contra hc
  obtain ⟨U,hu,hU,hV,hb⟩ := exists_cut ⟨x,hx⟩ hc
  rw [restrict_ground_eq] at hu hV
  have aux (T : Set α) (ht : T ⊆ S) (hxt : x ∈ T) (hd : Cut (M ↾ S) T)
      (hn : (S \ T).Nonempty) : False :=
    (ncard_lt_ncard ⟨ht,diff_nonempty.mp hn⟩).not_ge
      (hmin _ ((hh _).mpr ⟨ht.trans he,hxt,ha.subcut hd ht⟩))
  by_cases h : x ∈ U
  · exact aux U hu h hb hV
  · exact aux (S \ U) diff_subset ⟨hx,h⟩ hb.compl (by rwa [diff_diff_cancel_left hu])

lemma count_pos (h : M.E.Nonempty) : 0 < c M := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨_,hs,_⟩ := component_exists hx
  exact Finset.card_pos.mpr ⟨_,hs⟩

lemma connected_of_count (h : c M = 1) : Connected M := by
  obtain ⟨S,hs⟩ := Finset.card_eq_one.mp h
  obtain ⟨he,hc,_⟩ := mem_components.mp (show S ∈ components M by simp [hs])
  have : S = M.E := he.antisymm fun x hx => by
    obtain ⟨T,ht,hx'⟩ := component_exists hx
    rwa [Finset.mem_singleton.mp (hs ▸ ht : T ∈ ({S} : Finset _))] at hx'
  rwa [this, restrict_ground_eq_self] at hc

lemma component_subset (hs : S ∈ components M) (ht : T ∈ components M)
    (h : (S ∩ T).Nonempty) : S ⊆ T := by
  obtain ⟨he,hc,_⟩ := mem_components.mp hs
  obtain ⟨x,hx,hy⟩ := h
  rcases (mem_components.mp ht).2.2.side (restrict_minor M he) hc with a|a
  · exact a
  · exact ((a hx).2 hy).elim

lemma count_le (M : Matroid α) : c M ≤ M.E.ncard := by
  rcases M.E.eq_empty_or_nonempty with h|⟨a,ha⟩
  · have hh : components M = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun S hs => ?_
      obtain ⟨he,hc,_⟩ := mem_components.mp hs
      exact (hc.1.mono he).ne_empty h
    simp [c,hh]
  let f (S : Set α) := if h : S.Nonempty then h.choose else a
  have hf (S) (hs : S ∈ components M) : f S ∈ S := by
    have hn : S.Nonempty := (mem_components.mp hs).2.1.1
    simp only [f,dif_pos hn]; exact hn.choose_spec
  rw [ncard_eq_toFinset_card M.E]
  apply Finset.card_le_card_of_injOn f
  · exact fun S hs => (Finite.mem_toFinset _).mpr ((mem_components.mp hs).1 (hf S hs))
  · intro S hs T ht he
    have h : f S ∈ T := he.symm ▸ hf T ht
    exact (component_subset hs ht ⟨_,hf _ hs,h⟩).antisymm (component_subset ht hs ⟨_,h,hf _ hs⟩)

lemma component_size (hm : Clean M) (hs : S ∈ components M) : 2 ≤ S.ncard := by
  obtain ⟨he,hc,ha⟩ := mem_components.mp hs
  have hp := (ncard_pos).mpr (show S.Nonempty from hc.1)
  by_contra hn
  obtain ⟨e,rfl⟩ := ncard_eq_one.mp (show S.ncard = 1 by omega)
  have he' := singleton_subset_iff.mp he
  have h₁ : rk M {e} = 1 := by
    rw [rk, (loopless_iff_forall_isNonloop.mp hm.1 e he').eRk_eq]; rfl
  have h₂ : rk M✶ {e} = 1 := by
    rw [rk, (loopless_iff_forall_isNonloop.mp hm.2 e he').eRk_eq]; rfl
  have hh := rk_dual M he
  rw [ncard_singleton] at hh
  have := ha.full he
  omega

lemma Uniform.connected {r} (hu : Uniform M r) (hr : 0 < r) (hn : r < M.E.ncard) :
    Connected M := by
  refine ⟨(ncard_pos).mp (by omega),fun S hs hS hT => ?_⟩
  rw [rank,hu M.E Subset.rfl,hu S hs,hu _ diff_subset]
  have := ncard_diff_add_ncard_of_subset hs
  have := (ncard_pos).mpr hS
  have := (ncard_pos).mpr hT
  omega

lemma connected_pair {M : Matroid α} (h : Connected M) (hn : 2 ≤ M.E.ncard) :
    ∃ K, K ≤m M ∧ Connected K ∧ K.E.ncard = 2 := by
  by_cases hh : M.E.ncard = 2
  · exact ⟨M,IsMinor.refl,h,hh⟩
  obtain ⟨e,he⟩ := h.1
  have := ncard_diff_singleton_add_one he
  have aux : ∃ N, Step M N := by
    by_cases hd : Connected (M ＼ {e})
    · exact ⟨_,h,hd,e,he,Or.inl rfl⟩
    exact ⟨_,h,(h.alternative he ((ncard_pos).mp (by omega)) hd).1,e,he,Or.inr rfl⟩
  obtain ⟨N,hs⟩ := aux
  have := hs.size
  obtain ⟨K,hk,hc,hn⟩ := connected_pair hs.2.1 (by omega)
  exact ⟨K,hk.trans hs.minor,hc,hn⟩
termination_by M.E.ncard
decreasing_by omega
end Speyer
