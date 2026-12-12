import Speyer.Pointed
import Speyer.Components

/-! A connected component of a greedy face is a minor. The proof
saturates the prefixes immediately before and after a weight level,
breaking ties in favor of a specified subset of that level. -/
noncomputable section
namespace Speyer
open Matroid Set
variable {α : Type} [Finite α] {P Q : Matroid α} {S T X U : Set α} {w : α → ℝ}

def Maximizers (P Q : Matroid α) (w : α → ℝ) :=
  ∀ U, Q.IsBase U ↔ P.IsBase U ∧ ∀ V, P.IsBase V → score V w ≤ score U w

lemma Face.maximizers (h : Face Q P) : ∃ w, Maximizers P Q w := by
  obtain ⟨_,w,hw⟩ := h
  exact ⟨w,fun U => by simpa [score,LinearMap.sum_apply] using hw U⟩

omit [Finite α] in
lemma exchange_into (hu : P.IsBase U) {y} (hy : y ∉ U)
    (hi : P.Indep (insert y (U ∩ T))) :
    ∃ x ∈ U \ T, P.IsBase (insert y (U \ {x})) := by
  obtain ⟨V,hv,hsub,hle⟩ := hi.exists_isBase_subset_union_isBase hu
  have hn : ¬ U ⊆ V := fun h =>
    hy ((hu.eq_of_subset_isBase hv h).symm ▸ hsub (mem_insert y _))
  obtain ⟨x,hx⟩ := diff_nonempty.mpr hn
  obtain ⟨z,hz,h⟩ := hu.exchange hv hx
  have he : z = y := by
    rcases (hle hz.1).resolve_right hz.2 with he|hm
    · exact he
    · exact (hz.2 hm.1).elim
  exact ⟨x,⟨hx.1,fun ht => hx.2 (hsub (Or.inr ⟨hx.1,ht⟩))⟩,he ▸ h⟩

lemma Maximizers.swap (h : Maximizers P Q w) (hu : Q.IsBase U)
    {x y} (hx : x ∈ U) (hy : y ∉ U) (hb : P.IsBase (insert y (U \ {x}))) :
    w y ≤ w x ∧ (w x ≤ w y → Q.IsBase (insert y (U \ {x}))) := by
  have hw := ((h _).mp hu).2
  have he := score_insert (show x ∉ U \ {x} by simp) w
  rw [insert_diff_singleton,insert_eq_of_mem hx] at he
  have he' := score_insert (show y ∉ U \ {x} from fun h => hy h.1) w
  have ht := hw _ hb
  rw [he,he'] at ht
  exact ⟨le_of_add_le_add_right ht,fun hh => (h _).mpr ⟨hb,
    fun V hv => (hw V hv).trans (by rw [he,he']; exact add_le_add_left hh _ )⟩⟩

lemma Maximizers.prefix_basis (h : Maximizers P Q w) (hu : Q.IsBase U) (ht : T ⊆ P.E)
    (hw : ∀ x ∈ P.E \ T, ∀ y ∈ T, w x < w y) : P.IsBasis (U ∩ T) T := by
  have hp := ((h U).mp hu).1
  apply (hp.indep.inter_right _).isBasis_of_forall_insert inter_subset_right
  intro y hy
  refine ⟨fun hi => ?_,insert_subset (ht hy.1) (inter_subset_right.trans ht)⟩
  have hy' : y ∉ U := fun h => hy.2 ⟨h,hy.1⟩
  obtain ⟨x,hx,hb⟩ := exchange_into hp hy' hi
  exact (hw x ⟨hp.subset_ground hx.1,hx.2⟩ y hy.1).not_ge (h.swap hu hx.1 hy' hb).1

lemma Maximizers.prefix_cut (h : Maximizers P Q w) (he : Q.E = P.E) (ht : T ⊆ P.E)
    (hw : ∀ x ∈ P.E \ T, ∀ y ∈ T, w x < w y) : Cut Q T := by
  have hs := ht.trans he.symm.subset
  obtain ⟨I,hi⟩ := Q.exists_isBasis T hs
  obtain ⟨J,hj⟩ := Q.exists_isBasis (Q.E \ T) diff_subset
  obtain ⟨U,hu,rfl⟩ := hi.exists_isBase
  obtain ⟨V,hv,rfl⟩ := hj.exists_isBase
  apply cut_of_le hs
  rw [rk_basis hi,rk_basis hj,← rk_basis (h.prefix_basis hu ht hw),
    rk_basis (h.prefix_basis hv ht hw),rank,rk_basis (isBasis_ground_iff.mpr hv),
    show V ∩ (Q.E \ T) = V \ T by have := hv.subset_ground;clear * - this; tauto_set,
    ← ncard_union_eq disjoint_sdiff_inter.symm,inter_union_diff]

lemma Maximizers.level (h : Maximizers P Q w) (he : Q.E = P.E)
    (hs : S ∈ components Q) : ∃ a : ℝ, ∀ y ∈ S, w y = a := by
  obtain ⟨hs,hc,_⟩ := mem_components.mp hs
  obtain ⟨e,he'⟩ := hc.1
  have hex : e ∈ S := he'
  have hm := restrict_minor Q hs
  have ht : S ⊆ {y | y ∈ P.E ∧ w e ≤ w y} := by
    have hh := h.prefix_cut he (T := {y | y ∈ P.E ∧ w e ≤ w y})
      (fun _ h => h.1) fun _ hx _ hy =>
        lt_of_lt_of_le (lt_of_not_ge (fun hw => hx.2 ⟨hx.1,hw⟩)) hy.2
    exact (hh.side hm hc).resolve_right fun hu => (hu hex).2 ⟨he.subset (hs hex),le_rfl⟩
  have hb := h.prefix_cut he (T := {y | y ∈ P.E ∧ w e < w y})
    (fun _ h => h.1) fun _ hx _ hy =>
      lt_of_le_of_lt (le_of_not_gt (fun hw => hx.2 ⟨hx.1,hw⟩)) hy.2
  have hh := (hb.side hm hc).resolve_left fun h => lt_irrefl _ (h hex).2
  exact ⟨w e,fun y hy => le_antisymm (le_of_not_gt (fun hw =>
    (hh hy).2 ⟨(ht hy).1,hw⟩)) (ht hy).2⟩

lemma Maximizers.tie (h : Maximizers P Q w) (hu : Q.IsBase U) (hi : Q.IsBasis (U ∩ X) X)
    (ht : T ⊆ P.E) (hx : X ⊆ P.E) {a : ℝ} (he : T = {y | y ∈ P.E ∧ a < w y})
    (hw : ∀ y ∈ X, w y = a) : P.IsBasis (U ∩ (X ∪ T)) (X ∪ T) := by
  have hp := ((h U).mp hu).1
  have hh := union_subset hx ht
  apply (hp.indep.inter_right _).isBasis_of_forall_insert inter_subset_right
  intro y hy
  refine ⟨fun hind => ?_,insert_subset (hh hy.1) (inter_subset_right.trans hh)⟩
  have hy' : y ∉ U := fun h => hy.2 ⟨h,hy.1⟩
  obtain ⟨x,hx',hb⟩ := exchange_into hp hy' hind
  obtain ⟨hle,hswap⟩ := h.swap hu hx'.1 hy' hb
  have hxa : w x ≤ a := le_of_not_gt fun h' => hx'.2 (Or.inr (he.symm ▸
    (show x ∈ {y | y ∈ P.E ∧ a < w y} from ⟨hp.subset_ground hx'.1,h'⟩)))
  rcases hy.1 with hxy|hty
  · have hh' := hswap (hxa.trans (hw y hxy).ge)
    have hu' : U ∩ X ⊆ U \ {x} := fun z hz => ⟨hz.1,fun e =>
      hx'.2 (Or.inl ((show z = x from e) ▸ hz.2))⟩
    exact hy' (hi.mem_of_insert_indep hxy (hh'.indep.subset (insert_subset_insert hu'))).1
  · rw [he] at hty
    exact hty.2.not_ge (hle.trans hxa)

theorem Face.component_minor (hf : Face Q P) (hs : S ∈ components Q) : Q ↾ S ≤m P := by
  obtain ⟨w,hw⟩ := hf.maximizers
  obtain ⟨a,ha⟩ := hw.level hf.1 hs
  let T := {y | y ∈ P.E ∧ a < w y}
  have ht : T ⊆ P.E := fun _ h => h.1
  have hs' := (mem_components.mp hs).1
  have hst : S ⊆ P.E \ T := fun x hx =>
    ⟨hf.1.subset (hs' hx),fun h => h.2.ne (ha _ hx).symm⟩
  have he : Q ↾ S = (P ／ T) ↾ S := by
    refine ext_rk rfl fun X hx => ?_
    change X ⊆ S at hx
    obtain ⟨I,hi⟩ := Q.exists_isBasis X (hx.trans hs')
    obtain ⟨U,hu,rfl⟩ := hi.exists_isBase
    have hb := hw.prefix_basis hu ht fun _ h _ hy =>
      lt_of_le_of_lt (le_of_not_gt fun h' => h.2 ⟨h.1,h'⟩) hy.2
    have hc := hw.tie hu hi ht ((hx.trans hst).trans diff_subset) rfl
      (fun y hy => ha y (hx hy))
    have hd : Disjoint (U ∩ X) (U ∩ T) :=
      Set.disjoint_left.mpr fun _ h h' => (hst (hx h.2)).2 h'.2
    rw [rk_rest _ hx,rk_rest _ hx,rk_basis hi]
    have hr := rk_con P ht (hx.trans hst)
    rw [rk_basis hb,rk_basis hc,inter_union_distrib_left,ncard_union_eq hd] at hr
    exact (Nat.add_right_cancel hr).symm
  rw [he]
  exact (restrict_minor _ (show S ⊆ (P ／ T).E from hst)).trans ⟨T,∅,by simp⟩

end Speyer
