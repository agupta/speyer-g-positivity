import Speyer.Rank

/-! Connected minor chains. If deletion separates, contraction preserves
each side of the separation, and two crossing separations are impossible. -/
noncomputable section
namespace Speyer
open Matroid Set
variable {α : Type} [Finite α] {M N K : Matroid α} {S T U V : Set α} {e : α}

/-- An additive cut, including the two trivial cuts. -/
def Cut (M : Matroid α) (S : Set α) :=
  ∀ X ⊆ M.E, rk M (X ∩ S) + rk M (X \ S) = rk M X

lemma cut_of_le (h : S ⊆ M.E) (hr : rk M S + rk M (M.E \ S) ≤ rank M) : Cut M S := by
  intro X hx
  have h₁ := rk_submod M X S
  have h₂ := rk_submod M (X ∪ S) (M.E \ S)
  rw [show (X ∪ S) ∩ (M.E \ S) = X \ S by tauto_set,
      show X ∪ S ∪ (M.E \ S) = M.E by tauto_set] at h₂
  have h₃ := rk_subadd M (X ∩ S) (X \ S)
  rw [inter_union_diff] at h₃
  unfold rank at hr
  omega

omit [Finite α] in
lemma Cut.compl (h : Cut M S) : Cut M (M.E \ S) := by
  intro X hx
  rw [show X ∩ (M.E \ S) = X \ S by tauto_set,
    show X \ (M.E \ S) = X ∩ S by tauto_set, add_comm, h X hx]

omit [Finite α] in
lemma Cut.full (h : Cut M S) (hs : S ⊆ M.E) : rk M S + rk M (M.E \ S) = rank M := by
  simpa [rank, inter_eq_self_of_subset_right hs] using h M.E Subset.rfl

lemma exists_cut (hn : M.E.Nonempty) (h : ¬ Connected M) :
    ∃ S ⊆ M.E, S.Nonempty ∧ (M.E \ S).Nonempty ∧ Cut M S := by
  unfold Connected at h
  simp only [hn, true_and, not_forall, not_lt, exists_prop] at h
  obtain ⟨S,hs,hS,hT,hr⟩ := h
  exact ⟨S, hs, hS, hT, cut_of_le hs hr⟩

lemma Cut.minor (h : Cut M S) (hk : K ≤m M) : Cut K S := by
  obtain ⟨C,D,hc,_,_,rfl⟩ := hk.exists_eq_contract_delete_disjoint
  intro X hx
  change X ⊆ (M.E \ C) \ D at hx
  have aux (Y : Set α) (hy : Y ⊆ X) :
      rk (M ／ C ＼ D) Y + rk M C = rk M (Y ∪ C) := by
    rw [rk_del _ (hy.trans hx), rk_con M hc ((hy.trans hx).trans diff_subset)]
  have h₁ := aux _ (inter_subset_left (t := S))
  have h₂ := aux _ (diff_subset (t := S))
  have h₃ := aux X Subset.rfl
  have he (Y : Set α) (hy : Y ⊆ X) :
      rk M (Y ∩ S ∪ C ∩ S) + rk M (Y \ S ∪ C \ S) = rk M (Y ∪ C) := by
    rw [← union_inter_distrib_right, ← union_diff_distrib, h _ (union_subset (hy.trans (hx.trans (diff_subset.trans diff_subset))) hc)]
  have a := he _ (inter_subset_left (t := S))
  have b := he _ (diff_subset (t := S))
  have d := he X Subset.rfl
  have := h C hc
  rw [inter_assoc, inter_self, show (X ∩ S) \ S = ∅ by tauto_set, empty_union] at a
  rw [show (X \ S) ∩ S = ∅ by tauto_set, empty_union,
    show (X \ S) \ S = X \ S by tauto_set] at b
  omega

lemma Cut.side (h : Cut M S) (hk : K ≤m M) (hc : Connected K) :
    K.E ⊆ S ∨ K.E ⊆ M.E \ S := by
  have h₁ := h.minor hk K.E Subset.rfl
  by_cases hx : (K.E ∩ S).Nonempty
  · left
    by_contra hn
    obtain ⟨x,hx',hx''⟩ := not_subset.mp hn
    have hh := hc.2 _ inter_subset_left hx ⟨x,hx',fun h' => hx'' h'.2⟩
    rw [show K.E \ (K.E ∩ S) = K.E \ S by tauto_set, h₁] at hh
    exact lt_irrefl _ hh
  · exact Or.inr fun x h' => ⟨hk.subset h',fun hs => hx ⟨x,h',hs⟩⟩

lemma Cut.transport (h : Cut M S) (hk : K ≤m M) (hs : K.E ⊆ S) (hE : M.E = N.E)
    (he : ∀ X ⊆ S, X ⊆ M.E → rk M X = rk N X) : K ≤m N := by
  obtain ⟨C,D,hc,_,_,rfl⟩ := hk.exists_eq_contract_delete_disjoint
  let T := C ∩ S
  let Y := (M.E \ C) \ D
  have hy : Y ⊆ N.E \ T := by unfold Y T; rw [← hE]; tauto_set
  have eq : M ／ C ＼ D = (N ／ T) ↾ Y := by
    refine ext_rk rfl fun X hx => ?_
    have hxs := hx.trans hs
    change X ⊆ Y at hx
    have hxc : X ⊆ M.E \ C := hx.trans diff_subset
    have hxt := hx.trans hy
    rw [rk_rest _ hx, rk_del _ hx]
    have h₁ := rk_con M hc hxc
    have h₂ := rk_con N (show T ⊆ N.E from inter_subset_left.trans (hc.trans hE.subset)) hxt
    have h₃ := h (X ∪ C) (union_subset (hxc.trans diff_subset) hc)
    rw [union_inter_distrib_right, inter_eq_self_of_subset_left hxs,
      show (X ∪ C) \ S = C \ S by clear * - hxs; tauto_set] at h₃
    have h₄ := h C hc
    have ht : T ⊆ M.E := inter_subset_left.trans hc
    rw [← he T inter_subset_right ht,
      ← he _ (union_subset hxs inter_subset_right) (union_subset (hxc.trans diff_subset) ht)] at h₂
    unfold T at h₂ ⊢
    omega
  rw [eq]
  exact (restrict_minor _ hy).trans ⟨T,∅,by simp⟩

lemma Connected.keep (h : Connected M) (he : e ∈ M.E)
    (hs : S ⊆ M.E \ {e}) (ht : ((M.E \ {e}) \ S).Nonempty)
    (ha : Cut (M ＼ {e}) S) (X : Set α) (hx : X ⊆ S) :
    rk (M ＼ {e}) X = rk (M ／ {e}) X := by
  let Y := (M.E \ {e}) \ S
  have hy : Y ⊆ M.E \ {e} := diff_subset
  have hr := ha.full hs
  change rk (M ＼ {e}) S + rk (M ＼ {e}) Y = rk (M ＼ {e}) (M.E \ {e}) at hr
  rw [rk_del _ hs, rk_del _ hy, rk_del _ Subset.rfl] at hr
  obtain ⟨h₁,h₂⟩ := h.drop he (ht.mono hy)
  have hc := h.2 Y (hy.trans diff_subset) ht ⟨e,he,fun hem => (hy hem).2 rfl⟩
  rw [show M.E \ Y = S ∪ {e} by have hse := singleton_subset_iff.mpr he; unfold Y; clear * - hs hse; tauto_set] at hc
  have hm := rk_submod M (X ∪ {e}) S
  rw [show (X ∪ {e}) ∩ S = X by tauto_set, show X ∪ {e} ∪ S = S ∪ {e} by tauto_set] at hm
  have := rk_con M (singleton_subset_iff.mpr he) (hx.trans hs)
  have := rk_subadd M X {e}
  rw [rk_del _ (hx.trans hs)]
  omega

omit [Finite α] in
lemma crossing (hE : M.E = N.E) (ha : Cut M S) (hb : Cut N U)
    (hs : S ⊆ M.E) (hu : U ⊆ M.E)
    (he : ∀ X ⊆ S, rk M X = rk N X)
    (hf : ∀ X ⊆ M.E \ S, rk M X = rk N X) :
    rk M U + rk M (M.E \ U) = rank M := by
  have a := ha U hu
  have b := ha (M.E \ U) diff_subset
  have d := hb S (hs.trans hE.subset)
  have f := hb (M.E \ S) (diff_subset.trans hE.subset)
  rw [← he _ inter_subset_left, ← he _ diff_subset, ← he _ Subset.rfl, inter_comm] at d
  rw [← hf _ inter_subset_left, ← hf _ diff_subset, ← hf _ Subset.rfl] at f
  rw [show (M.E \ U) ∩ S = S \ U by tauto_set,
      show (M.E \ U) \ S = (M.E \ S) \ U by tauto_set] at b
  rw [show (M.E \ S) ∩ U = U \ S by tauto_set] at f
  have := ha.full hs
  omega

lemma Connected.alternative (h : Connected M) (he : e ∈ M.E)
    (hn : (M.E \ {e}).Nonempty) (hd : ¬ Connected (M ＼ {e})) :
    Connected (M ／ {e}) ∧ ∀ K, Connected K → K ≤m (M ＼ {e}) → K ≤m (M ／ {e}) := by
  obtain ⟨S,hs,hS,hT,ha⟩ := exists_cut hn hd
  rw [delete_ground] at hs hT
  have hk := h.keep he hs hT ha
  have hq := h.keep he diff_subset
    (by rw [diff_diff_cancel_left hs]; exact hS) ha.compl
  refine ⟨?_, fun K hc hK => ?_⟩
  · by_contra hb
    obtain ⟨U,hu,hU,hV,hb⟩ := exists_cut hn hb
    have hc := crossing (M := M ＼ {e}) (N := M ／ {e}) rfl ha hb hs hu hk hq
    change U ⊆ M.E \ {e} at hu
    change ((M.E \ {e}) \ U).Nonempty at hV
    let V := (M.E \ {e}) \ U
    have hv : V ⊆ M.E \ {e} := diff_subset
    change rk (M ＼ {e}) U + rk (M ＼ {e}) V = rk (M ＼ {e}) (M.E \ {e}) at hc
    rw [rk_del _ hu, rk_del _ hv, rk_del _ Subset.rfl] at hc
    have hb' := hb.full hu
    change rk (M ／ {e}) U + rk (M ／ {e}) V = rk (M ／ {e}) (M.E \ {e}) at hb'
    have h₁ := h.2 U (hu.trans diff_subset) hU (hV.mono (by tauto_set))
    have h₂ := h.2 V (hv.trans diff_subset) hV (hU.mono (by unfold V; tauto_set))
    have hse := singleton_subset_iff.mpr he
    rw [show M.E \ U = V ∪ {e} by unfold V; clear * - hu hse; tauto_set] at h₁
    rw [show M.E \ V = U ∪ {e} by unfold V; clear * - hu hse; tauto_set] at h₂
    have := rk_con M hse hu
    have := rk_con M hse hv
    have hr := rk_con M hse (Subset.rfl : M.E \ {e} ⊆ M.E \ {e})
    rw [diff_union_of_subset hse, ← rank] at hr
    obtain ⟨_,_⟩ := h.drop he hn
    omega
  · rcases ha.side hK hc with hs'|ht'
    · exact ha.transport hK hs' rfl (fun X hx _ => hk X hx)
    · exact ha.compl.transport hK ht' rfl (fun X hx _ => hq X hx)

def Step (M N : Matroid α) : Prop :=
  Connected M ∧ Connected N ∧ ∃ e ∈ M.E, N = M ＼ {e} ∨ N = M ／ {e}

omit [Finite α] in
lemma Step.minor (h : Step M N) : N ≤m M := by
  obtain ⟨_,_,e,_,rfl|rfl⟩ := h
  · exact ⟨∅,{e},by simp⟩
  · exact ⟨{e},∅,by simp⟩

lemma Step.dual (h : Step M N) : Step M✶ N✶ := by
  obtain ⟨hm,hn,e,he,hd⟩ := h
  refine ⟨hm.dual,hn.dual,e,he,?_⟩
  rcases hd with rfl|rfl
  · exact Or.inr (dual_delete ..)
  · exact Or.inl (dual_contract ..)

lemma Connected.step_delete (h : Connected M) (he : e ∈ M.E)
    (hc : Connected K) (hk : K ≤m M ＼ {e}) : ∃ N, Step M N ∧ K ≤m N := by
  by_cases hd : Connected (M ＼ {e})
  · exact ⟨_,⟨h,hd,e,he,Or.inl rfl⟩,hk⟩
  obtain ⟨ha,hb⟩ := h.alternative he (hc.1.mono hk.subset) hd
  exact ⟨_,⟨h,ha,e,he,Or.inr rfl⟩,hb _ hc hk⟩

lemma Connected.step (h : Connected M) (hc : Connected K) (hk : K <m M) :
    ∃ N, Step M N ∧ K ≤m N := by
  obtain ⟨C,D,hC,hD,hcd,hd⟩ := hk.isMinor.exists_eq_contract_delete_disjoint
  rcases C.eq_empty_or_nonempty with rfl|⟨e,he⟩
  · rw [contract_empty] at hd
    rcases D.eq_empty_or_nonempty with rfl|⟨e,he⟩
    · exact (hk.ne (hd.trans (delete_empty _))).elim
    exact h.step_delete (hD he) hc ⟨∅,D,by
      rw [contract_empty, delete_delete, union_eq_self_of_subset_left (singleton_subset_iff.mpr he), hd]⟩
  · have hh : K ≤m M ／ {e} := ⟨C,D,by
      rw [contract_contract, union_eq_self_of_subset_left (singleton_subset_iff.mpr he), hd]⟩
    have hm := minor_dual hh
    rw [dual_contract] at hm
    obtain ⟨L,hl,hk'⟩ := h.dual.step_delete (hC he) hc.dual hm
    exact ⟨L✶, by simpa using hl.dual, by simpa using minor_dual hk'⟩

lemma Step.size (h : Step M N) : N.E.ncard + 1 = M.E.ncard := by
  obtain ⟨_,_,e,he,rfl|rfl⟩ := h <;> exact ncard_diff_singleton_add_one he

/-- Brylawski–Seymour connected minor theorem, retaining the actual labels. -/
theorem connected_minor_chain {M : Matroid α} (h : Connected M) (hc : Connected K) (hk : K ≤m M) :
    Relation.ReflTransGen Step M K := by
  by_cases he : K = M
  · exact he ▸ Relation.ReflTransGen.refl
  obtain ⟨N,hs,hn⟩ := h.step hc (isStrictMinor_iff_isMinor_ne.mpr ⟨hk,he⟩)
  have := hs.size
  exact (connected_minor_chain hs.2.1 hc hn).head hs
termination_by M.E.ncard
decreasing_by omega

end Speyer
