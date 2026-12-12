import Speyer.Flats

/-! Connectedness implies that score differences span the dual of the
quotient by constants. This proves the chart condition at every vertex. -/
noncomputable section
namespace Speyer
open Matroid Set
open scoped Classical
variable {α : Type} [Finite α] {N A : Matroid α} {x y z : α} {B : Basis N}

def Linked (B : Basis N) (x y : α) : Prop :=
  ∃ d : Basis N → ℝ, ∀ v : α → ℝ,
    ∑ J, d J * (score B.val - score J.val) v = v x - v y

lemma Linked.refl (B : Basis N) (x : α) : Linked B x x := ⟨0,by simp⟩
lemma Linked.symm (h : Linked B x y) : Linked B y x := by
  obtain ⟨d,h⟩ := h
  exact ⟨-d,fun v => by simp only [Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,h,neg_sub]⟩

lemma Linked.trans (h : Linked B x y) (k : Linked B y z) : Linked B x z := by
  obtain ⟨d,h⟩ := h
  obtain ⟨e,k⟩ := k
  exact ⟨d+e,fun v => by simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,h,k,
    sub_add_sub_cancel]⟩

lemma score_insert {U : Set α} (hx : x ∉ U) (v : α → ℝ) :
    score (insert x U) v = v x + score U v := by
  rw [score,score,Set.Finite.toFinset_insert,Finset.sum_insert (by simpa)]
  rfl

lemma Linked.exchange (B : Basis N) {U : Set α} (hx : x ∈ U) (hy : y ∉ U)
    (hu : N.IsBase U) (hv : N.IsBase (insert y (U \ {x}))) : Linked B x y := by
  let I : Basis N := ⟨U,hu⟩
  let J : Basis N := ⟨_,hv⟩
  refine ⟨fun K => (if K = J then 1 else 0) - (if K = I then 1 else 0),fun v => ?_⟩
  simp only [sub_mul,ite_mul,one_mul,zero_mul,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,LinearMap.sub_apply]
  have h₁ := score_insert (show x ∉ U \ {x} by simp) v
  rw [insert_diff_singleton,insert_eq_of_mem hx] at h₁
  have h₂ := score_insert (show y ∉ U \ {x} from fun h => hy h.1) v
  dsimp only [J,I]; rw [h₁,h₂];ring

lemma linked_count (B : Basis N) {U V : Set α} (hu : N.IsBase U) (hv : N.IsBase V)
    (S : Set α) (hS : ∀ x y, Linked B x y → x ∈ N.E → y ∈ N.E → (x ∈ S ↔ y ∈ S)) :
    (U ∩ S).ncard = (V ∩ S).ncard := by
  by_cases hs : U ⊆ V
  · rw [hu.eq_of_subset_isBase hv hs]
  obtain ⟨x,hx⟩ := diff_nonempty.mpr hs
  obtain ⟨y,hy,hv'⟩ := hu.exchange hv hx
  have he := hS x y (Linked.exchange B hx.1 hy.2 hu hv') (hu.subset_ground hx.1) (hv.subset_ground hy.1)
  rw [← linked_count B hv' hv S hS]
  by_cases h : x ∈ S
  · have hy' := he.mp h
    rw [show insert y (U \ {x}) ∩ S = insert y ((U ∩ S) \ {x}) by
      clear * - hy'; ext a; by_cases ha : a = y <;> simp [ha,hy',and_right_comm],
      ncard_insert_of_notMem (fun h => hy.2 h.1.1),ncard_diff_singleton_add_one (show x ∈ U ∩ S from ⟨hx.1,h⟩)]
  · have hy' := mt he.mpr h
    rw [show insert y (U \ {x}) ∩ S = U ∩ S by
      clear * - h hy'; ext a; by_cases ha : a ∈ S
      · have : a ≠ x := fun he => h (he ▸ ha)
        have : a ≠ y := fun he => hy' (he ▸ ha)
        simp_all
      · simp [ha]]
termination_by (U \ V).ncard
decreasing_by
  refine ncard_lt_ncard ?_
  exact ⟨by clear * - hy; rintro a ⟨ha,hb⟩
            rcases ha with rfl|h
            · exact (hb hy.1).elim
            · exact ⟨h.1,hb⟩,
    fun h => by have ht := (h hx).1; rcases ht with h'|h'
                · exact hx.2 (h'.symm ▸ hy.1)
                · exact h'.2 rfl⟩

lemma Linked.all (hn : Connected N) (B : Basis N) (hx : x ∈ N.E) (hy : y ∈ N.E) :
    Linked B x y := by
  let S := {z | z ∈ N.E ∧ Linked B x z}
  have hs : S ⊆ N.E := fun _ h => h.1
  have hh (i j) (h : Linked B i j) (hi : i ∈ N.E) (hj : j ∈ N.E) :
      i ∈ S ↔ j ∈ S := ⟨fun a => ⟨hj,a.2.trans h⟩,fun a => ⟨hi,a.2.trans h.symm⟩⟩
  by_contra h
  have hcut := hn.2 S hs ⟨x,hx,Linked.refl _ _⟩ ⟨y,hy,fun hh => h hh.2⟩
  obtain ⟨I,hi⟩ := N.exists_isBasis S hs
  obtain ⟨J,hj⟩ := N.exists_isBasis (N.E \ S) diff_subset
  obtain ⟨U,hu,rfl⟩ := hi.exists_isBasis_inter_eq_of_superset hs
  obtain ⟨V,hv,rfl⟩ := hj.exists_isBasis_inter_eq_of_superset diff_subset
  rw [rk_basis hi,rk_basis hj,linked_count B (isBasis_ground_iff.mp hu)
      (isBasis_ground_iff.mp hv) S hh,rank,rk_basis hv,
    show V ∩ (N.E \ S) = V \ S by have := hv.subset; clear * - this; tauto_set,
    ← ncard_union_eq disjoint_sdiff_inter.symm,inter_union_diff] at hcut
  exact (lt_irrefl _ hcut).elim


lemma flag_left {s} (hs : s ∈ (flats A).fan) (i : Flat A) (hi : i ∈ s) :
    ∃ x ∈ i.val, ∀ k ∈ s, k < i → x ∉ k.val := by
  obtain ⟨hb,hc⟩ := (flats A).mem_fan.mp hs
  let T := s.filter (fun k => k < i)
  by_cases hn : T.Nonempty
  · obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image T (flats A).r hn
    obtain ⟨hit,hji⟩ := Finset.mem_filter.mp hj
    obtain ⟨x,hx,hx'⟩ := Set.exists_of_ssubset (show j.val ⊂ i.val from hji)
    refine ⟨x,hx,fun k hk he h => hx' ((?_ : k.val ⊆ j.val) h)⟩
    rcases hc k hk j hit with hl|hl
    · exact hl
    · have hle := hmax k (Finset.mem_filter.mpr ⟨hk,he⟩)
      exact (hl.eq_or_lt.resolve_right fun ht => ((flats A).strict ht).not_ge hle).symm.le
  · obtain ⟨x,hx,_⟩ := Set.exists_of_ssubset
      (show (flats A).lo.val ⊂ i.val from (hb i hi).1)
    exact ⟨x,hx,fun k hk he => (hn ⟨k,Finset.mem_filter.mpr ⟨hk,he⟩⟩).elim⟩

lemma flag_right {s} (hs : s ∈ (flats A).fan) (i : Flat A) (hi : i ∈ s) :
    ∃ y ∈ A.E, y ∉ i.val ∧ ∀ k ∈ s, i < k → y ∈ k.val := by
  obtain ⟨hb,hc⟩ := (flats A).mem_fan.mp hs
  let T := s.filter (fun k => i < k)
  by_cases hn : T.Nonempty
  · obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image T (flats A).r hn
    obtain ⟨hit,hij⟩ := Finset.mem_filter.mp hj
    obtain ⟨y,hy,hy'⟩ := Set.exists_of_ssubset (show i.val ⊂ j.val from hij)
    refine ⟨y,j.property.subset_ground hy,hy',fun k hk he => (?_ : j.val ⊆ k.val) hy⟩
    rcases hc j hit k hk with hl|hl
    · exact hl
    · have hle := hmin k (Finset.mem_filter.mpr ⟨hk,he⟩)
      exact (hl.eq_or_lt.resolve_right fun ht => ((flats A).strict ht).not_ge hle).symm.le
  · obtain ⟨y,hy,hy'⟩ := Set.exists_of_ssubset (show i.val ⊂ A.E from (hb i hi).2)
    exact ⟨y,hy,hy',fun k hk he => (hn ⟨k,Finset.mem_filter.mpr ⟨hk,he⟩⟩).elim⟩

theorem Connected.pointed (hn : Connected N) (he : A.E = N.E) (B : Basis N) :
    Pointed A N B := by
  intro s hs i hi
  obtain ⟨x,hx,hl⟩ := flag_left hs i hi
  obtain ⟨y,hy,hy',hr⟩ := flag_right hs i hi
  obtain ⟨d,hd⟩ := Linked.all hn B (he.subset (i.property.subset_ground hx)) (he.subset hy)
  refine ⟨d,fun k hk => ?_⟩
  unfold slope
  rw [hd]
  by_cases h : k = i
  · subst k; simp [ray,hx,hy']
  rw [if_neg h]
  rcases ((flats A).mem_fan.mp hs).2 k hk i hi with hle|hle
  · have hx' := hl k hk (hle.lt_of_ne h)
    have hy'' : y ∉ k.val := fun h => hy' (hle h)
    simp [ray,hx',hy'']
  · have hy'' := hr k hk (hle.lt_of_ne (Ne.symm h))
    have hx' : x ∈ k.val := hle hx
    simp [ray,hx',hy'']

end Speyer
