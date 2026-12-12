import Speyer.Generic

/-! Morse grouping for pointed full-dimensional chambers. We work with
the whole quotient star, including all its interval factors at once. -/
noncomputable section
namespace Speyer
open Polynomial Finset
open scoped Classical
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def starFan (F : Finset (Finset ι)) (σ : Finset ι) :=
  univ.filter fun s => Disjoint σ s ∧ σ ∪ s ∈ F

lemma mem_star {F : Finset (Finset ι)} {σ s} :
    s ∈ starFan F σ ↔ Disjoint σ s ∧ σ ∪ s ∈ F := by simp [starFan]

lemma star_down {F : Finset (Finset ι)} (hF : Downward F) (σ) : Downward (starFan F σ) := by
  intro s hs t ht
  obtain ⟨hd,h⟩ := mem_star.mp hs
  exact mem_star.mpr ⟨hd.mono_right ht,hF _ h _ (union_subset_union Subset.rfl ht)⟩

lemma sign_shift {h k : ℕ} (hk : k ≤ h) (n : ℕ) :
    (-1 : ℤ[X]) ^ (h + (k+n)) = (-1) ^ (h-k+n) := by
  rw [show h+(k+n) = (k+k)+(h-k+n) by omega,pow_add,sign_even,one_mul]

namespace Chart
variable {C : Chart ι κ} {w : κ → ℝ} {σ τ : Finset ι} {x : ι → ℝ}

def support (x : ι → ℝ) : Finset ι := univ.filter fun i => 0 < x i

def assigned (C : Chart ι κ) (w : κ → ℝ) (σ τ : Finset ι) :=
  ∃ x, C.optimal w τ x ∧ support x = σ

lemma optimal.contains (hx : C.optimal w τ x) : support x ⊆ τ := by
  intro i hi
  by_contra hn
  exact (mem_filter.mp hi).2.ne (hx.1.2.1 i hn).symm

lemma optimal.restrict (hx : C.optimal w τ x) : C.optimal w (support x) x := by
  refine ⟨⟨hx.1.1,fun i hi => ?_,hx.1.2.2⟩,hx.2.1,
    fun i hi => hx.2.2 i (hx.contains hi)⟩
  exact le_antisymm (not_lt.mp fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)) (hx.1.1 i)

lemma assigned.critical (ha : C.assigned w σ τ) : C.assigned w σ σ := by
  obtain ⟨x,hx,rfl⟩ := ha
  exact ⟨x,hx.restrict,rfl⟩

lemma assigned_iff (hs : σ ∈ C.fan) (ht : τ ∈ C.fan) (hw : C.Generic w)
    (hx : C.optimal w σ x) (he : support x = σ) :
    C.assigned w σ τ ↔ σ ⊆ τ ∧ ∀ i ∈ τ \ σ, C.grad w x i < 0 := by
  constructor
  · rintro ⟨y,hy,hy'⟩
    have hu := hy.restrict
    rw [hy'] at hu
    have hxy := hx.unique hu hs
    subst y
    have hst := he ▸ hy.contains
    refine ⟨hst,fun i hi => ?_⟩
    obtain ⟨hit,his⟩ := mem_sdiff.mp hi
    exact lt_of_le_of_ne (hy.2.2 i hit).1
      (hw σ hs i his (C.down _ ht _ (insert_subset_iff.mpr ⟨hit,hst⟩)) x hx)
  · rintro ⟨hst,hg⟩
    refine ⟨x,⟨⟨hx.1.1,fun i hi => hx.1.2.1 i (mt (@hst i) hi),hx.1.2.2⟩,hx.2.1,
      fun i hi => ?_⟩,he⟩
    by_cases h : i ∈ σ
    · exact hx.2.2 _ h
    · exact ⟨(hg _ (mem_sdiff.mpr ⟨hi,h⟩)).le,fun h' => ((hx.1.2.1 i h).not_gt h').elim⟩

def index (C : Chart ι κ) (m : ℕ) (Q : Finset ι → ℤ[X]) :=
  ∑ τ ∈ C.fan, if C.selected τ then (-1 : ℤ[X])^(m+τ.card) * Q τ else 0

def group (C : Chart ι κ) (w : κ → ℝ) (m : ℕ) (Q : Finset ι → ℤ[X]) (σ : Finset ι) :=
  ∑ τ ∈ C.fan, if C.assigned w σ τ then (-1 : ℤ[X])^(m+τ.card) * Q τ else 0

theorem partition (C : Chart ι κ) (hw : ∀ j, 0 < w j) (m : ℕ) (Q : Finset ι → ℤ[X]) :
    C.index m Q = ∑ σ ∈ C.fan, C.group w m Q σ := by
  unfold index group
  rw [sum_comm]
  apply sum_congr rfl
  intro τ ht
  by_cases hs : C.selected τ
  · obtain ⟨x,hx⟩ := hs.optimal w
    rw [if_pos hs,sum_eq_single_of_mem (support x) (C.down _ ht _ hx.contains),
      if_pos (show C.assigned w (support x) τ from ⟨x,hx,rfl⟩)]
    intro σ _ hn
    refine if_neg ?_
    rintro ⟨y,hy,rfl⟩
    exact hn (congrArg support (hy.unique hx ht))
  · rw [if_neg hs]
    exact (sum_eq_zero fun σ _ => if_neg fun ⟨_,hy,_⟩ => hs (hy.selected hw ht)).symm

lemma local_filter (F : Finset (Finset ι)) (Q : Finset ι → ℤ[X]) (h : ℕ) (p : ι → Prop) :
    localIndex F Q h p = ∑ τ ∈ F.filter (fun τ => ∀ i ∈ τ, p i),
      (-1 : ℤ[X])^(h+τ.card) * Q τ := by
  rw [sum_filter,localIndex]
  apply sum_congr rfl
  intro t _
  split <;> simp_all

theorem group_eq (hs : σ ∈ C.fan) (hw : C.Generic w) (hx : C.optimal w σ x)
    (he : support x = σ) {m} (hm : σ.card ≤ m) (Q : Finset ι → ℤ[X]) :
    C.group w m Q σ =
      localIndex (starFan C.fan σ) (fun s => Q (σ ∪ s)) (m - σ.card)
        (fun i => C.grad w x i < 0) := by
  rw [group,← sum_filter,local_filter]
  symm
  apply sum_bij (fun s _ => σ ∪ s)
  · intro s hs'
    obtain ⟨hs',hg⟩ := mem_filter.mp hs'
    obtain ⟨hd,ht⟩ := mem_star.mp hs'
    refine mem_filter.mpr ⟨ht,(assigned_iff hs ht hw hx he).mpr ⟨subset_union_left,?_⟩⟩
    rwa [union_sdiff_cancel_left hd]
  · intro s h t k hh
    have he := congrArg (fun u => u \ σ) hh
    simpa only [union_sdiff_cancel_left (mem_star.mp (mem_filter.mp h).1).1,
      union_sdiff_cancel_left (mem_star.mp (mem_filter.mp k).1).1] using he
  · intro τ ht
    obtain ⟨ht,ha⟩ := mem_filter.mp ht
    obtain ⟨hst,hg⟩ := (assigned_iff hs ht hw hx he).mp ha
    exact ⟨τ \ σ,mem_filter.mpr ⟨mem_star.mpr ⟨Finset.disjoint_left.mpr (fun _ ha hb => (mem_sdiff.mp hb).2 ha),
      by rwa [union_sdiff_of_subset hst]⟩,hg⟩,union_sdiff_of_subset hst⟩
  · intro s h
    rw [card_union_of_disjoint (mem_star.mp (mem_filter.mp h).1).1,sign_shift hm]

def form (C : Chart ι κ) (a : κ → ℝ) (i : ι) := ∑ j, a j * C.slope j i

/-- Only forms annihilating the old cone and generic on its link are needed. -/
def LocalPositive (C : Chart ι κ) (m : ℕ) (Q : Finset ι → ℤ[X]) :=
  ∀ σ ∈ C.fan, ∀ a, (∀ i ∈ σ, C.form a i = 0) →
    (∀ i ∉ σ, insert i σ ∈ C.fan → C.form a i ≠ 0) →
    NN (localIndex (starFan C.fan σ) (fun s => Q (σ ∪ s)) (m-σ.card)
      (fun i => 0 < C.form a i))

lemma group_form {m} (Q : Finset ι → ℤ[X]) (hs : σ ∈ C.fan)
    (hw : C.Generic w) (hb : σ.card ≤ m) :
    C.group w m Q σ = 0 ∨ ∃ a, (∀ i ∈ σ, C.form a i = 0) ∧
      (∀ i ∉ σ, insert i σ ∈ C.fan → C.form a i ≠ 0) ∧
      C.group w m Q σ = localIndex (starFan C.fan σ) (fun s => Q (σ ∪ s)) (m-σ.card)
        (fun i => 0 < C.form a i) := by
  by_cases hc : C.assigned w σ σ
  · obtain ⟨x,hx,he⟩ := hc
    have hf (i) : C.form (-(C.weight w x)) i = -C.grad w x i := by
      simp [form,grad,sum_neg_distrib]
    refine Or.inr ⟨-(C.weight w x),?_,?_,?_⟩
    · intro i hi
      have hm : i ∈ support x := he.symm ▸ hi
      rw [hf,(hx.2.2 _ hi).2 (mem_filter.mp hm).2,neg_zero]
    · intro i hi hj
      rw [hf];exact neg_ne_zero.mpr (hw σ hs i hi hj x hx)
    · simpa only [hf,neg_pos] using group_eq hs hw hx he hb Q
  · exact Or.inl (sum_eq_zero fun _ _ => if_neg fun ha => hc ha.critical)

theorem pointed_chamber {m} {Q : Finset ι → ℤ[X]} (hb : ∀ σ ∈ C.fan, σ.card ≤ m)
    (hl : C.LocalPositive m Q) : NN (C.index m Q) := by
  obtain ⟨w,hp,hw⟩ := C.generic_exists
  rw [C.partition hp]
  apply HasNonnegativeQuotient.sum
  intro σ hs
  rcases group_form Q hs hw (hb σ hs) with he|⟨a,hz,hg,he⟩
  · rw [he]; exact HasNonnegativeQuotient.zero _
  · rw [he]; exact hl σ hs a hz hg

end Chart
end Speyer
