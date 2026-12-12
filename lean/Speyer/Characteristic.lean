import Speyer.Flats

/-! The interval Möbius sum in ordinary subset notation. Group subsets by
the closure of their union with the lower endpoint. -/
noncomputable section
namespace Speyer
open Polynomial Finset Matroid IncidenceAlgebra
open scoped Classical
variable {α : Type} [Finite α] {M : Matroid α} {a b c : Flat M}

def block (a b : Flat M) := (b.val \ a.val).toFinite.toFinset

def spanFlat (a : Flat M) (U : Finset α) : Flat M :=
  ⟨M.closure (↑U ∪ a.val),M.isFlat_closure _⟩

lemma mem_block {U : Finset α} :
    U ∈ (block a b).powerset ↔ (U : Set α) ⊆ b.val \ a.val := by
  rw [mem_powerset,← coe_subset,block,Set.Finite.coe_toFinset]

lemma span_interval {U : Finset α} (hu : U ∈ (block a b).powerset) (hac : a ≤ c) :
    spanFlat a U ∈ Icc a c ↔ U ∈ (block a c).powerset := by
  have ha := a.property.subset_ground
  have hs : ↑U ∪ a.val ⊆ M.E := Set.union_subset
    ((mem_block.mp hu).trans (Set.diff_subset.trans b.property.subset_ground)) ha
  have ht := M.subset_closure _ hs
  rw [mem_Icc,mem_block]
  constructor
  · intro h i hi
    exact ⟨h.2 (ht (.inl hi)),(mem_block.mp hu hi).2⟩
  · intro h
    exact ⟨Set.subset_union_right.trans ht,
      (M.closure_subset_closure (Set.union_subset (h.trans Set.diff_subset) hac)).trans
        c.property.closure.subset⟩

def mobFiber (a b c : Flat M) : ℤ[X] :=
  ∑ U ∈ (block a b).powerset with spanFlat a U = c, (-1 : ℤ[X])^U.card

lemma fiber_total (hac : a ≤ c) (hcb : c ≤ b) :
    (∑ i ∈ Icc a c, mobFiber a b i) = if a = c then 1 else 0 := by
  have he : ((block a b).powerset.filter fun U => spanFlat a U ∈ Icc a c) =
      (block a c).powerset := by
    ext U
    rw [mem_filter]
    refine ⟨fun h => (span_interval h.1 hac).mp h.2,fun hu => ?_⟩
    have hh := mem_block.mpr ((mem_block.mp hu).trans (Set.diff_subset_diff_left hcb))
    exact ⟨hh,(span_interval hh hac).mpr hu⟩
  unfold mobFiber
  simp only [sum_filter]
  rw [sum_comm]
  simp only [sum_ite_eq,← sum_filter,he]
  have hz : block a c = ∅ ↔ a = c := by
    rw [block,Set.Finite.toFinset_eq_empty,Set.diff_eq_empty]
    exact ⟨fun h => le_antisymm hac h,by rintro rfl; exact Set.Subset.rfl⟩
  have hp := prod_one_add (f := fun _ : α => (-1 : ℤ[X])) (block a c)
  simp only [prod_const,add_neg_cancel] at hp
  rw [← hp]
  split
  next h => rw [hz.mpr h,card_empty,pow_zero]
  next h => rw [zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr (mt hz.mp h)))]

lemma fiber_mu {c : Flat M} (hac : a ≤ c) (hcb : c ≤ b) : mobFiber a b c = mu ℤ[X] a c := by
  have he := (fiber_total hac hcb).trans (sum_Icc_mu_right (𝕜 := ℤ[X]) a c).symm
  rw [Icc_eq_cons_Ico hac,sum_cons,sum_cons] at he
  have hh : (∑ i ∈ Ico a c, mobFiber a b i) = ∑ i ∈ Ico a c, mu ℤ[X] a i := by
    apply sum_congr rfl
    intro i hi
    exact fiber_mu (mem_Ico.mp hi).1 ((mem_Ico.mp hi).2.le.trans hcb)
  rw [hh] at he
  exact add_right_cancel he
termination_by (flats M).r c
decreasing_by exact (flats M).strict (mem_Ico.mp hi).2

def subsetCharacteristic (P : Matroid α) : ℤ[X] :=
  ∑ U ∈ P.E.toFinite.toFinset.powerset, (-1 : ℤ[X])^U.card * X ^ rk P U

theorem interval_characteristic (hab : a < b) :
    (1-X) * (flats M).Y a b = subsetCharacteristic (interval M a.val b.val) := by
  have hm (U) (hu : U ∈ (block a b).powerset) : spanFlat a U ∈ Icc a b :=
    (span_interval hu hab.le).mpr hu
  rw [(flats M).moebius hab,subsetCharacteristic]
  change _ = ∑ U ∈ (block a b).powerset, _
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro i hi
  rw [← fiber_mu (mem_Icc.mp hi).1 (mem_Icc.mp hi).2,mobFiber,mul_sum]
  apply sum_congr rfl
  intro U hu
  obtain ⟨hU,rfl⟩ := mem_filter.mp hu
  have hs := mem_block.mp hU
  have hr := rk_con (M ↾ b.val) (show a.val ⊆ b.val from hab.le) hs
  rw [rk_rest M hab.le,rk_rest M (Set.union_subset (hs.trans Set.diff_subset) hab.le)] at hr
  have he : (flats M).r (spanFlat a U) - (flats M).r a = rk (interval M a.val b.val) U := by
    change rk M (M.closure (↑U ∪ a.val)) - rk M a.val = rk ((M ↾ b.val) ／ a.val) U
    rw [show rk M (M.closure (↑U ∪ a.val)) = rk M (↑U ∪ a.val) by simp [rk]]
    dsimp only at hr; omega
  rw [he,mul_comm]

lemma subset_degree (P : Matroid α) : (subsetCharacteristic P).natDegree ≤ rank P := by
  apply natDegree_sum_le_of_forall_le
  intro U hu
  have hs : (U : Set α) ⊆ P.E := by
    simpa only [Set.Finite.coe_toFinset] using coe_subset.mpr (mem_powerset.mp hu)
  exact natDegree_mul_le.trans (by simpa [natDegree_pow] using rk_mono P hs)

lemma interval_degree (hab : a < b) :
    ((flats M).Y a b).natDegree + 1 ≤ (flats M).r b - (flats M).r a := by
  by_cases hn : (flats M).Y a b = 0
  · have := (flats M).strict hab
    rw [hn,natDegree_zero];omega
  have hd : (1-X : ℤ[X]).natDegree = 1 :=
    (natDegree_sub_eq_right_of_natDegree_lt (by simp)).trans natDegree_X
  have hz : (1-X : ℤ[X]) ≠ 0 := by intro h; simp [h] at hd
  have h := subset_degree (interval M a.val b.val)
  rw [← interval_characteristic hab,natDegree_mul hz hn,hd,add_comm] at h
  have hs : a.val ⊆ b.val := hab.le
  have hr := rk_con (M ↾ b.val) hs (Set.Subset.rfl : b.val \ a.val ⊆ b.val \ a.val)
  rw [Set.diff_union_of_subset hs,rk_rest M hs,rk_rest M Set.Subset.rfl] at hr
  apply h.trans
  change rk ((M ↾ b.val) ／ a.val) (b.val \ a.val) ≤ rk M b.val - rk M a.val
  omega

lemma strict_Y (M : Matroid α) : Paths.Strict (flats M).Y := by
  intro a b hab
  refine (le_of_ne_zero hab).lt_of_ne ?_
  rintro rfl
  apply hab
  simp [RankedInterval.Y,(flats M).h_diag]

lemma flag_degree (a b : Flat M) (s : Finset (Flat M))
    (hne : Paths.path (flats M).Y a b s ≠ 0) :
    (Paths.path (flats M).Y a b s).natDegree + s.card + 1 + (flats M).r a ≤
      (flats M).r b := by
  have hl := (flats M).strict (Paths.support (strict_Y M) hne).1
  rw [Paths.expand]
  by_cases hs : s = ∅
  · subst s
    have := interval_degree (Paths.support (strict_Y M) hne).1
    simp only [if_true,sum_empty,add_zero,card_empty]
    omega
  rw [if_neg hs,zero_add]
  have aux (i) (hi : i ∈ s)
      (hn : (flats M).Y a i * Paths.path (flats M).Y i b (s.erase i) ≠ 0) :
      ((flats M).Y a i * Paths.path (flats M).Y i b (s.erase i)).natDegree +
        s.card + 1 + (flats M).r a ≤ (flats M).r b := by
    have hd := interval_degree (strict_Y M _ _ (left_ne_zero_of_mul hn))
    have ht := (flats M).strict (strict_Y M _ _ (left_ne_zero_of_mul hn))
    have hh := flag_degree i b (s.erase i) (right_ne_zero_of_mul hn)
    have hc := card_erase_add_one hi
    have hm := natDegree_mul_le (p := (flats M).Y a i) (q := Paths.path (flats M).Y i b (s.erase i))
    omega
  rw [Paths.expand,if_neg hs,zero_add] at hne
  obtain ⟨i,hi,hh⟩ := exists_ne_zero_of_sum_ne_zero hne
  have := aux i hi hh
  have hd : (∑ i ∈ s, (flats M).Y a i * Paths.path (flats M).Y i b (s.erase i)).natDegree ≤
      (flats M).r b - (s.card+1+(flats M).r a) := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    by_cases hz : (flats M).Y a j * Paths.path (flats M).Y j b (s.erase j) = 0
    · simp [hz]
    have := aux j hj hz
    omega
  omega
termination_by s.card
decreasing_by exact card_erase_lt_of_mem hi

/-- Homogenization of a flag weight discards no coefficients. -/
theorem weight_degree (M : Matroid α) (s : Finset (Flat M)) :
    (Paths.path (flats M).Y (flats M).lo (flats M).hi s).natDegree ≤ rank M - 1 - s.card := by
  by_cases hz : Paths.path (flats M).Y (flats M).lo (flats M).hi s = 0
  · simp [hz]
  have hh := flag_degree _ _ _ hz
  rw [show (flats M).r (flats M).hi = rank M from rfl] at hh
  omega
end Speyer
