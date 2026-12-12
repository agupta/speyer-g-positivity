import Speyer.Purity
import Mathlib.Combinatorics.Matroid.Sum
import Mathlib.Combinatorics.Matroid.Constructions

/-! Fixing the coordinates J to one and restoring those coordinates
by a disjoint sum with a free matroid. -/
noncomputable section
namespace Speyer
open Matroid Set
open scoped Classical
variable {α : Type} [Finite α] {M P Q : Matroid α} {U J : Set α}

lemma face_of_maximizers (he : Q.E = P.E) {w} (h : Maximizers P Q w) : Face Q P :=
  ⟨he,w,fun I => by simpa [score,LinearMap.sum_apply] using h I⟩

omit [Finite α] in
lemma coloop_indep (hj : J ⊆ M.coloops) : M.Indep J := M.coloops_indep.subset hj

omit [Finite α] in
lemma base_drop (hj : J ⊆ U) (hu : M.IsBase U) : (M ／ J).IsBase (U \ J) := by
  rw [(hu.indep.subset hj).contract_isBase_iff,diff_union_of_subset hj]
  exact ⟨hu,disjoint_sdiff_left⟩

lemma Face.coloops (hf : Face Q P) (hj : J ⊆ P.coloops) : J ⊆ Q.coloops := by
  obtain ⟨_,hw⟩ := hf.maximizers
  intro i hi
  exact isColoop_iff_forall_mem_isBase.mpr fun U hu => ((hw U).mp hu).1.coloops_subset (hj hi)

lemma score_union (hd : Disjoint U J) (w : α → ℝ) :
    score (U ∪ J) w = score U w + score J w := by
  have hh : Disjoint U.toFinite.toFinset J.toFinite.toFinset := by
    rw [← Finset.disjoint_coe]; simpa
  simp only [score,Finite.toFinset_union U.toFinite J.toFinite,Finset.sum_union hh,
    LinearMap.add_apply]

lemma Face.contract (hf : Face Q P) (hj : J ⊆ P.coloops) : Face (Q ／ J) (P ／ J) := by
  obtain ⟨w,hw⟩ := hf.maximizers
  apply face_of_maximizers (by simp [hf.1]) (w := w)
  intro U
  rw [(coloop_indep (hf.coloops hj)).contract_isBase_iff,
    (coloop_indep hj).contract_isBase_iff,hw]
  constructor
  · rintro ⟨⟨hu,hm⟩,hd⟩
    refine ⟨⟨hu,hd⟩,fun V hv => ?_⟩
    obtain ⟨hv,hd'⟩ := (coloop_indep hj).contract_isBase_iff.mp hv
    have hh := hm _ hv
    rwa [score_union hd,score_union hd',add_le_add_iff_right] at hh
  · rintro ⟨⟨hu,hd⟩,hm⟩
    refine ⟨⟨hu,fun V hv => ?_⟩,hd⟩
    have hs := hj.trans hv.coloops_subset
    have hh := add_le_add_left (hm _ (base_drop hs hv)) (score J w)
    rwa [← score_union disjoint_sdiff_left,← score_union hd,diff_union_of_subset hs] at hh

omit [Finite α] in
def restore (P : Matroid α) (J : Set α) (hd : Disjoint P.E J) :=
  P.disjointSum (freeOn J) hd

omit [Finite α] in
lemma restore_base (hd : Disjoint P.E J) :
    (restore P J hd).IsBase U ↔ J ⊆ U ∧ P.IsBase (U \ J) := by
  rw [restore,disjointSum_isBase_iff,freeOn_isBase_iff,freeOn_ground,
    inter_eq_right]
  constructor
  · rintro ⟨hu,hs,h⟩
    have he : U \ J = U ∩ P.E := by
      exact subset_antisymm (fun _ hz => ⟨hz.1,(h hz.1).resolve_right hz.2⟩)
        (fun _ hz => ⟨hz.1,disjoint_left.mp hd hz.2⟩)
    exact ⟨hs,he.symm ▸ hu⟩
  · rintro ⟨hs,hu⟩
    have ht := hu.subset_ground
    have he : U ∩ P.E = U \ J := by
      exact subset_antisymm (fun _ hz => ⟨hz.1,disjoint_left.mp hd hz.2⟩)
        (fun _ hz => ⟨hz.1,ht hz⟩)
    exact ⟨he.symm ▸ hu,hs,by tauto_set⟩

omit [Finite α] in
lemma restore_coloops (hd : Disjoint P.E J) : J ⊆ (restore P J hd).coloops := by
  intro i hi
  exact isColoop_iff_forall_mem_isBase.mpr fun _ hu => ((restore_base hd).mp hu).1 hi

omit [Finite α] in
lemma restore_contract (hd : Disjoint P.E J) : (restore P J hd) ／ J = P := by
  refine ext_isBase (by simp [restore,union_diff_right,hd.sdiff_eq_left]) fun U hU => ?_
  have h : Disjoint U J := Disjoint.mono_left hU disjoint_sdiff_left
  rw [(coloop_indep (restore_coloops hd)).contract_isBase_iff,restore_base,
    union_diff_right,h.sdiff_eq_left]
  simp [h]

lemma score_bound (J U : Set α) : score U (ray J) ≤ J.ncard := by
  rw [score_ray]
  exact_mod_cast ncard_le_ncard (inter_subset_right (s := U))

lemma score_full : score U (ray J) = (J.ncard : ℝ) ↔ J ⊆ U := by
  rw [score_ray,Nat.cast_inj]
  exact ⟨fun h => (inter_eq_right.mp (eq_of_subset_of_ncard_le inter_subset_right h.ge)),
    fun h => by rw [inter_eq_right.mpr h]⟩

lemma coordinate_face (hi : M.Indep J) :
    Face (restore (M ／ J) J disjoint_sdiff_left) M := by
  apply face_of_maximizers (by simp [restore,diff_union_of_subset hi.subset_ground]) (w := ray J)
  intro U
  rw [restore_base,hi.contract_isBase_iff]
  constructor
  · rintro ⟨hs,hh⟩
    rw [diff_union_of_subset hs] at hh
    exact ⟨hh.1,fun V _ => (score_bound J V).trans_eq (score_full.mpr hs).symm⟩
  · rintro ⟨hu,hm⟩
    obtain ⟨V,hv,hs⟩ := hi.exists_isBase_superset
    have hh := score_full.mp (le_antisymm (score_bound J U)
      ((score_full.mpr hs).ge.trans (hm V hv)))
    rw [diff_union_of_subset hh]
    exact ⟨hh,hu,disjoint_sdiff_left⟩

lemma restore_face (hj : J ⊆ M.coloops) (hf : Face P (M ／ J)) (hd : Disjoint P.E J) :
    Face (restore P J hd) M := by
  obtain ⟨w,hw⟩ := hf.maximizers
  apply face_of_maximizers (by simp [restore,hf.1,
    diff_union_of_subset (hj.trans M.coloops_subset_ground)]) (w := w)
  intro U
  rw [restore_base,hw,(coloop_indep hj).contract_isBase_iff]
  constructor
  · rintro ⟨hs,⟨hu,_⟩,hm⟩
    rw [diff_union_of_subset hs] at hu
    refine ⟨hu,fun V hv => ?_⟩
    have hv' := hj.trans hv.coloops_subset
    have hh := add_le_add_left (hm _ (base_drop hv' hv)) (score J w)
    rwa [← score_union disjoint_sdiff_left,← score_union disjoint_sdiff_left,
      diff_union_of_subset hs,diff_union_of_subset hv'] at hh
  · rintro ⟨hu,hm⟩
    have hs := hj.trans hu.coloops_subset
    rw [diff_union_of_subset hs]
    refine ⟨hs,⟨hu,disjoint_sdiff_left⟩,fun V hv => ?_⟩
    obtain ⟨hv,hd'⟩ := (coloop_indep hj).contract_isBase_iff.mp hv
    have hh := hm _ hv
    rw [← diff_union_of_subset hs,score_union disjoint_sdiff_left,score_union hd',
      add_le_add_iff_right] at hh
    exact hh
end Speyer
