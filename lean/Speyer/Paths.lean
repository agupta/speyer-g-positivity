import Speyer.FlagSum

/-! A strict matrix assigns a product to a chain. Summing over orders
avoids choosing a linear extension. At most one order contributes. -/
noncomputable section
namespace Speyer.Paths
open Finset
open scoped Classical
variable {F R : Type} [Fintype F] [DecidableEq F] [CommRing R]

def path (H : F → F → R) (a b : F) (s : Finset F) : R :=
  (if s = ∅ then H a b else 0) +
    ∑ i ∈ s.attach, H a i * path H i b (s.erase i)
termination_by s.card
decreasing_by exact card_erase_lt_of_mem i.property

omit [Fintype F] in
lemma expand (H : F → F → R) (a b : F) (s : Finset F) :
    path H a b s = (if s = ∅ then H a b else 0) +
      ∑ i ∈ s, H a i * path H i b (s.erase i) := by
  rw [path,← sum_attach s (fun i => H a i * path H i b (s.erase i))]

variable [PartialOrder F]

def Chain (a b : F) (s : Finset F) :=
  (∀ i ∈ s, a < i ∧ i < b) ∧ ∀ i ∈ s, ∀ j ∈ s, i ≤ j ∨ j ≤ i

def Strict (H : F → F → R) := ∀ a b, H a b ≠ 0 → a < b

omit [Fintype F] in
lemma support {H : F → F → R} (h : Strict H) {a b : F} {s : Finset F}
    (hne : path H a b s ≠ 0) : a < b ∧ Chain a b s := by
  rw [expand] at hne
  by_cases hs : s = ∅
  · subst s; exact ⟨h _ _ (by simpa using hne),by simp [Chain]⟩
  rw [if_neg hs,zero_add] at hne
  obtain ⟨i,hi,hp⟩ := exists_ne_zero_of_sum_ne_zero hne
  have hh := h a i (left_ne_zero_of_mul hp)
  obtain ⟨hb,hk,hl⟩ := support h (right_ne_zero_of_mul hp)
  refine ⟨hh.trans hb,fun j hj => ?_,fun j hj k hk' => ?_⟩
  · rcases eq_or_ne j i with rfl|ht
    · exact ⟨hh,hb⟩
    obtain ⟨hu,hv⟩ := hk _ (mem_erase.mpr ⟨ht,hj⟩)
    exact ⟨hh.trans hu,hv⟩
  · have aux (x) (hx : x ∈ s) : i ≤ x := by
      rcases eq_or_ne x i with rfl|ht
      · exact le_rfl
      exact (hk _ (mem_erase.mpr ⟨ht,hx⟩)).1.le
    rcases eq_or_ne j i with rfl|ht
    · exact Or.inl (aux _ hk')
    rcases eq_or_ne k i with rfl|hu
    · exact Or.inr (aux _ hj)
    exact hl _ (mem_erase.mpr ⟨ht,hj⟩) _ (mem_erase.mpr ⟨hu,hk'⟩)
termination_by s.card
decreasing_by exact card_erase_lt_of_mem hi

def all (H : F → F → R) (u : R) (a b : F) := refineSum univ (path H a b) u

omit [PartialOrder F] in
lemma push (i : F) (f : Finset F → R) (hz : ∀ s, i ∈ s → f s = 0)
    (u : R) (t : Finset F) :
    (∑ s : Finset F, if t ⊆ s then u^(s \ t).card * (if i ∈ s then f (s.erase i) else 0)
      else 0) =
    (if i ∈ t then refineSum univ f u (t.erase i) else 0) + u * refineSum univ f u t := by
  have he (s : Finset F) :
      (if t ⊆ s then u^(s \ t).card * (if i ∈ s then f (s.erase i) else 0) else 0) =
        if i ∈ s then (if t ⊆ s then u^(s \ t).card * f (s.erase i) else 0) else 0 := by
    split_ifs <;> simp
  simp_rw [he]
  rw [← sum_filter]
  have aux : (∑ s ∈ univ.filter (fun s : Finset F => i ∈ s),
      if t ⊆ s then u^(s \ t).card * f (s.erase i) else 0) =
      (∑ s ∈ univ.filter (fun s : Finset F => i ∉ s),
      if t.erase i ⊆ s then u^(insert i s \ t).card * f s else 0) := by
    refine sum_bij' (fun s _ => s.erase i) (fun s _ => insert i s) ?_ ?_ ?_ ?_ ?_
    · simp
    · simp
    · intro s hs; exact insert_erase (mem_filter.mp hs).2
    · intro s hs; exact erase_insert (mem_filter.mp hs).2
    · intro s hs
      have hi := (mem_filter.mp hs).2
      have hh : t ⊆ s ↔ t.erase i ⊆ s.erase i := by
        rw [← subset_insert_iff,insert_erase hi]
      simp only [insert_erase hi,hh]
  rw [aux]
  have cut (v : Finset F) : refineSum univ f u v =
      ∑ s ∈ univ.filter (fun s : Finset F => i ∉ s),
        if v ⊆ s then u^(s \ v).card * f s else 0 := by
    symm
    apply sum_subset (filter_subset _ _)
    intro s _ hs
    have hh : i ∈ s := by simpa using hs
    simp [hz _ hh]
  rw [cut,cut,mul_sum]
  by_cases ht : i ∈ t
  · rw [if_pos ht,show (∑ s ∈ univ.filter (fun s : Finset F => i ∉ s),
      u * (if t ⊆ s then u^(s \ t).card * f s else 0)) = 0 from
        sum_eq_zero fun s hs => by rw [if_neg (fun h => (mem_filter.mp hs).2 (h ht)),mul_zero],add_zero]
    apply sum_congr rfl
    intro s hs
    rw [insert_sdiff_of_mem _ ht,show s \ t = s \ t.erase i by
      have hi := (mem_filter.mp hs).2
      simpa only [insert_erase ht] using sdiff_insert_of_notMem hi (t.erase i)]
  · rw [if_neg ht,zero_add,erase_eq_of_notMem ht]
    apply sum_congr rfl
    intro s hs
    have hi := (mem_filter.mp hs).2
    rw [insert_sdiff_of_notMem _ ht,card_insert_of_notMem (fun h => hi (mem_sdiff.mp h).1),pow_succ']
    split <;> simp [mul_assoc]


omit [PartialOrder F] in
def equations (H : F → F → R) (u : R) (a b : F) (s : Finset F)
    (Q : F → Finset F → R) :=
  (if s = ∅ then H a b else 0) +
    ∑ i, H a i * ((if i ∈ s then Q i (s.erase i) else 0) + u * Q i s)

lemma recurrence {H : F → F → R} (h : Strict H) (u : R) (a b : F) (t : Finset F) :
    all H u a b t = equations H u a b t (fun i => all H u i b) := by
  have hex (s : Finset F) : (if t ⊆ s then u^(s \ t).card * path H a b s else 0) =
      (if s = ∅ then (if t = ∅ then H a b else 0) else 0) +
      ∑ i, H a i * (if t ⊆ s then u^(s \ t).card *
        (if i ∈ s then path H i b (s.erase i) else 0) else 0) := by
    rw [expand]
    by_cases hs : s = ∅
    · simp [hs]
    rw [if_neg hs,zero_add,if_neg hs,zero_add]
    by_cases ht : t ⊆ s
    · simp only [if_pos ht,mul_ite,mul_zero,mul_sum,sum_ite_mem,univ_inter]
      apply sum_congr rfl
      intro i _
      ring
    simp [ht]
  unfold all refineSum
  simp_rw [hex]
  rw [sum_add_distrib,sum_ite_eq',if_pos (mem_univ _),sum_comm]
  unfold equations
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← mul_sum, push i _ (fun s hi => by
    by_contra hn
    exact lt_irrefl _ ((support h hn).2.1 i hi).1)]
  rfl

omit [PartialOrder F] in
lemma resolvent_path (H Y : F → F → R) (u : R)
    (hy : ∀ a b, Y a b = H a b + u * ∑ i, H a i * Y i b)
    (a b : F) (t : Finset F) :
    path Y a b t = equations H u a b t (fun i => path Y i b) := by
  have he (k : F) :
      Y a k * path Y k b (t.erase k) =
        H a k * path Y k b (t.erase k) +
        ∑ i, H a i * (u * (Y i k * path Y k b (t.erase k))) := by
    rw [hy a k,add_mul,mul_assoc,sum_mul,mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  rw [expand]
  unfold equations
  simp only [mul_add,sum_add_distrib,mul_ite,mul_zero,sum_ite_mem,univ_inter]
  by_cases ht : t = ∅
  · subst t
    simp only [sum_empty, if_true,add_zero,zero_add]
    rw [hy a b,mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by rw [expand];simp [mul_left_comm]
  simp only [if_neg ht,zero_add,he,sum_add_distrib]
  rw [sum_comm (s := t)]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [expand,if_neg ht,zero_add,mul_sum,mul_sum]

theorem path_refinements {H Y : F → F → R} (h : Strict H) (u : R)
    (hy : ∀ a b, Y a b = H a b + u * ∑ i, H a i * Y i b)
    (a b : F) (t : Finset F) : all H u a b t = path Y a b t := by
  rw [recurrence h,resolvent_path H Y u hy]
  unfold equations
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases he : H a i = 0
  · simp [he]
  have hi := h _ _ he
  dsimp only
  rw [path_refinements h u hy i b (t.erase i),path_refinements h u hy i b t]
termination_by (Finset.univ.filter fun i => a < i).card
decreasing_by all_goals
  apply card_lt_card
  exact ⟨fun k hk => mem_filter.mpr ⟨mem_univ _,hi.trans (mem_filter.mp hk).2⟩,
    fun hs => lt_irrefl i (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ i,hi⟩))).2⟩

end Speyer.Paths
