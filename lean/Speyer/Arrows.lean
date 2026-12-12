import Speyer.Blocks

/-! A forward arrow inserts a positive ray or removes a negative one.
The latter is Gysin and raises the Chow degree. -/
noncomputable section
namespace Speyer
open Module Finset
open scoped Classical
variable {ι : Type}

/-- Source and target of a nonzero restriction or Gysin block. -/
inductive Move (b : Bool) (l : ι → ℝ) (i : ι) : Slot ι → Slot ι → Prop
  | restrict (s : Finset ι) (k) : i ∉ s → (0 < l i ↔ b = false) →
      Move b l i ⟨s,k⟩ ⟨insert i s,k⟩
  | gysin (s : Finset ι) (k) : i ∉ s → (0 < l i ↔ b = true) →
      Move b l i ⟨insert i s,k⟩ ⟨s,k+1⟩

def weight (l c : ι → ℝ) (r : Slot ι) :=
  (-1 : ℝ)^r.2 * ∏ i ∈ r.1, if 0 < l i then c i else (-c i)⁻¹

variable {b : Bool} {l : ι → ℝ} {i : ι} {r u : Slot ι}

lemma Move.orientation (hm : Move b l i r u) :
    (i ∈ r.1 ↔ ¬ (0 < l i ↔ b = false)) ∧ (i ∈ u.1 ↔ (0 < l i ↔ b = false)) := by
  cases hm with
  | restrict s k hi hp | gysin s k hi hp =>
    cases b <;> simp [hi,hp]

lemma Move.no_repeat {v : Slot ι} (hm : Move b l i r u) (hn : Move b l i u v) : False := by
  have hh := hm.orientation.2
  have hk := hn.orientation.1
  tauto

lemma Move.grade (hm : Move b l i r u) :
    colIndex l u = colIndex l r + (if b then 1 else 0) ∧
    rowIndex l u = rowIndex l r + (if b then 0 else 1) := by
  cases hm with
  | restrict s k hi hp | gysin s k hi hp =>
    cases b <;> simp [colIndex,rowIndex,posCount,negCount,filter_insert,hi,hp,-not_lt] <;> omega

lemma Move.depth (hm : Move b l i r u) (h : ℕ) :
    depthIndex h u = depthIndex h r - 1 := by
  rw [slot_depth h l u,slot_depth h l r,hm.grade.1,hm.grade.2]
  split <;> omega

lemma Move.ratio (hm : Move false l i r u) (c : ι → ℝ) (hc : c i ≠ 0) :
    weight l c u = c i * weight l c r := by
  cases hm with
  | restrict s k hi hp =>
    simp [weight,prod_insert hi,hp]
    ring
  | gysin s k hi hp =>
    simp [weight,prod_insert hi,hp,pow_succ]
    field_simp
end Speyer
