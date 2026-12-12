import Speyer.Euler

/-! A coordinate presentation of the direct sum of the graded star spaces.
We use pairs (cone, Chow degree) and explicit coordinate projections. -/
noncomputable section
namespace Speyer
open Module Finset
open scoped Classical

variable {ι V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

abbrev Slot (ι : Type) := Σ _ : Finset ι, ℕ

def slots (F : Finset (Finset ι)) (h : ℕ) : Finset (Slot ι) :=
  F.sigma fun s => range (if s.card ≤ h then h-s.card+1 else 0)

def colIndex (l : ι → ℝ) (r : Slot ι) : ℤ := ↑(r.2 + negCount (fun i => 0 < l i) r.1)
def rowIndex (l : ι → ℝ) (r : Slot ι) : ℤ := ↑(r.2 + posCount (fun i => 0 < l i) r.1)
def depthIndex (h : ℕ) (r : Slot ι) : ℤ := (h:ℤ) - r.1.card - 2*r.2

lemma slot_depth (h : ℕ) (l : ι → ℝ) (r : Slot ι) :
    depthIndex h r = (h:ℤ) - colIndex l r - rowIndex l r := by
  unfold depthIndex colIndex rowIndex
  have := sign_count (fun i => 0 < l i) r.1
  omega

structure Blocks (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (F : Finset (Finset ι)) (h : ℕ) where
  B : Slot ι → Submodule ℝ V
  covers : (slots F h).sup B = ⊤
  proj : Slot ι → End ℝ V
  onBlock : ∀ r ∈ slots F h, ∀ u ∈ slots F h, ∀ x ∈ B u, proj r x = if r = u then x else 0

namespace Blocks
variable {F : Finset (Finset ι)} {h : ℕ} (T : Blocks V F h)

lemma induction {S : Finset (Slot ι)} {P : V → Prop} {x : V} (hx : x ∈ S.sup T.B)
    (base : ∀ r ∈ S, ∀ y ∈ T.B r, P y) (zero : P 0)
    (add : ∀ y z, P y → P z → P (y+z)) : P x := by
  rw [Finset.sup_eq_iSup] at hx
  exact Submodule.iSup_induction (motive := P) _ hx (fun r _ hr =>
    Submodule.iSup_induction (motive := P) _ hr (base r) zero add) zero add

lemma all_blocks {P : V → Prop} (x : V)
    (base : ∀ r ∈ slots F h, ∀ y ∈ T.B r, P y) (zero : P 0)
    (add : ∀ y z, P y → P z → P (y+z)) : P x :=
  T.induction (by rw [T.covers]; trivial : x ∈ (slots F h).sup T.B) base zero add

def slice (P : Slot ι → Prop) := ((slots F h).filter P).sup T.B

lemma include_block {P : Slot ι → Prop} {r : Slot ι} (hr : r ∈ slots F h) (hp : P r) :
    T.B r ≤ T.slice P := le_sup (f := T.B) (mem_filter.mpr ⟨hr,hp⟩)

lemma per_slice {P : Slot ι → Prop} {Q : V → Prop} (x) (hx : x ∈ T.slice P)
    (base : ∀ r ∈ slots F h, P r → ∀ y ∈ T.B r, Q y)
    (zero : Q 0) (add : ∀ y z, Q y → Q z → Q (y+z)) : Q x :=
  T.induction hx (fun r hr => (mem_filter.mp hr).elim (base r)) zero add

def K (l : ι → ℝ) (p q : ℤ) := T.slice fun r => colIndex l r = p ∧ rowIndex l r = q
def col (l : ι → ℝ) (p : ℤ) := ∑ r ∈ slots F h with colIndex l r = p, T.proj r

lemma col_apply (l : ι → ℝ) (p : ℤ) {r : Slot ι} (hr : r ∈ slots F h) {x} (hx : x ∈ T.B r) :
    T.col l p x = if colIndex l r = p then x else 0 := by
  rw [col, LinearMap.sum_apply]
  refine Eq.trans (sum_congr rfl fun u hu => T.onBlock u (mem_filter.mp hu).1 _ hr _ hx) ?_
  simp [hr]

lemma supported (l : ι → ℝ) (p q : ℤ) (hq : q < 0 ∨ (h:ℤ) < q) :
    T.K l p q = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  refine T.per_slice (P := fun r => colIndex l r = p ∧ rowIndex l r = q)
    (Q := fun y => y ∈ (⊥ : Submodule ℝ V)) x hx ?_ (Submodule.zero_mem _)
    (fun _ _ => Submodule.add_mem _)
  intro r hr he _ _
  have hk := mem_range.mp (mem_sigma.mp hr).2
  have hc := sign_count (fun i => 0 < l i) r.1
  unfold rowIndex at he
  split at hk <;> omega

variable [FiniteDimensional ℝ V]

lemma rank_sum (S : Finset (Slot ι)) (hs : S ⊆ slots F h) :
    finrank ℝ ↥(S.sup T.B) = ∑ r ∈ S, finrank ℝ (T.B r) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert r S hr ih =>
    obtain ⟨hr',hs⟩ := insert_subset_iff.mp hs
    have hd : Disjoint (T.B r) (S.sup T.B) := by
      apply Submodule.disjoint_def.mpr
      intro x hx hx'
      have he : T.proj r x = 0 := by
        refine T.induction (P := fun x => T.proj r x = 0) hx' (fun u hu y hy => ?_) (map_zero _) ?_
        · dsimp only; rw [T.onBlock _ hr' u (hs hu) _ hy,if_neg (by rintro rfl; contradiction)]
        · intro y z hy hz; rw [map_add,hy,hz,zero_add]
      rwa [T.onBlock _ hr' _ hr' _ hx,if_pos rfl] at he
    have hh := Submodule.finrank_sup_add_finrank_inf_eq (T.B r) (S.sup T.B)
    rw [hd.eq_bot,finrank_bot,add_zero] at hh
    rw [sup_insert,hh,sum_insert hr,ih hs]

lemma rank_slice (P : Slot ι → Prop) :
    finrank ℝ (T.slice P) = ∑ r ∈ slots F h, if P r then finrank ℝ (T.B r) else 0 := by
  rw [slice,T.rank_sum _ (filter_subset _ _),sum_filter]

lemma dimensions (l : ι → ℝ) (m : Finset ι → ℕ → ℕ)
    (hb : ∀ s ∈ F, s.card ≤ h)
    (hm : ∀ r ∈ slots F h, finrank ℝ (T.B r) = m r.1 r.2) (p q : ℕ) :
    finrank ℝ (T.K l p q) = gradedDim F m (fun i => 0 < l i) h p q := by
  rw [K,T.rank_slice,slots,sum_sigma,gradedDim]
  apply sum_congr rfl
  intro s hs
  rw [if_pos (hb s hs)]
  apply sum_congr rfl
  intro k hk
  rw [hm ⟨s,k⟩ (mem_sigma.mpr ⟨hs,by rwa [if_pos (hb s hs)]⟩)]
  simp only [colIndex,rowIndex,Int.ofNat_inj,ite_and]
end Blocks
end Speyer
