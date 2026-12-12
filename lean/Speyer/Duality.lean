import Speyer.Grading

/-! Poincaré duality on a summand pairs degree k with h - |σ| - k.
This gives complementary bidegrees after the ray signs are reversed. -/
noncomputable section
namespace Speyer
open Module Finset
open scoped Classical
variable {ι V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {F : Finset (Finset ι)} {h : ℕ} {a l : ι → ℝ} {t : ℝ} {r : Slot ι}

def opposite (h : ℕ) (u : Slot ι) : Slot ι := ⟨u.1,h-u.1.card-u.2⟩

lemma slot_bound (hr : r ∈ slots F h) : r.1.card + r.2 ≤ h := by
  have hh := mem_range.mp (mem_sigma.mp hr).2
  split at hh <;> omega

lemma opposite_slot (hr : r ∈ slots F h) :
    opposite h r ∈ slots F h ∧ opposite h (opposite h r) = r := by
  have hh := slot_bound hr
  refine ⟨mem_sigma.mpr ⟨(mem_sigma.mp hr).1,mem_range.mpr ?_⟩,?_⟩
  · simp only [opposite]; split <;> omega
  · simp only [opposite,show h-r.1.card-(h-r.1.card-r.2) = r.2 by omega]

lemma opposite_index (hr : r ∈ slots F h) (hl : ∀ i ∈ r.1, l i ≠ 0) :
    colIndex l (opposite h r) = (h:ℤ) - colIndex (-l) r ∧
    rowIndex l (opposite h r) = (h:ℤ) - rowIndex (-l) r := by
  have hp : posCount (fun i => 0 < -l i) r.1 = negCount (fun i => 0 < l i) r.1 := by
    apply congrArg Finset.card
    apply filter_congr
    intro i hi
    simp [lt_iff_le_and_ne,hl i hi,Ne.symm (hl i hi)]
  have := slot_bound hr
  have := sign_count (fun i => 0 < l i) r.1
  have := sign_count (fun i => 0 < -l i) r.1
  simp only [colIndex,rowIndex,Pi.neg_apply,opposite]
  omega

variable [Fintype ι]

/-- Opposite sign choices with PD on elementary blocks. The two
Euclidean realizations may use different coordinates on the same V. -/
structure StarPair (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (F : Finset (Finset ι)) (m : Finset ι → ℕ → ℕ)
    (h : ℕ) (a l : ι → ℝ) (t : ℝ) where
  pos : Polarized V F h a l t
  neg : Polarized V F h a (-l) t
  sameOrder : pos.maps.order = neg.maps.order
  pd : End ℝ V
  perfect : Function.Injective pd
  dualBlock : ∀ r ∈ slots F h, (neg.blocks.B r).map pd = pos.blocks.B (opposite h r)
  orthogonal : ∀ r ∈ slots F h, ∀ u ∈ slots F h, r.1 ≠ u.1 →
    ∀ x ∈ pos.blocks.B r, ∀ y ∈ neg.blocks.B u, inner ℝ x (pd y) = 0
  pairing : ∀ i x y, inner ℝ (pos.maps.move false i x) (pd y) =
    inner ℝ x (pd (neg.maps.move false i y))
  hilbert : ∀ r ∈ slots F h, finrank ℝ (pos.blocks.B r) = m r.1 r.2

namespace StarPair
variable [FiniteDimensional ℝ V] {m : Finset ι → ℕ → ℕ} (P : StarPair V F m h a l t)

abbrev G := P.pos.grading
abbrev J := P.neg.grading

lemma complementary (hl : ∀ s ∈ F, ∀ i ∈ s, l i ≠ 0) (p q : ℤ) :
    (P.J.K (h-p) (h-q)).map P.pd = P.G.K p q := by
  change (P.neg.blocks.K (-l) _ _).map _ = P.pos.blocks.K l _ _
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    apply P.neg.blocks.slice_le
    rintro r hr ⟨hp,hq⟩
    apply Submodule.map_le_iff_le_comap.mp
    rw [P.dualBlock _ hr]
    apply P.pos.blocks.include_block (opposite_slot hr).1
    have := opposite_index hr (hl _ (mem_sigma.mp hr).1)
    constructor <;> omega
  · apply P.pos.blocks.slice_le
    rintro r hr ⟨hp,hq⟩
    obtain ⟨hu,he⟩ := opposite_slot hr
    have hi := opposite_index hu (hl _ (mem_sigma.mp hu).1)
    rw [he] at hi
    have he' := P.dualBlock _ hu
    rw [he] at he'
    rw [← he']
    apply Submodule.map_mono
    apply P.neg.blocks.include_block hu
    constructor <;> omega

lemma signs (i : ι) (x y : V) :
    inner ℝ (P.pos.maps.parity i x) (P.pd y) = inner ℝ x (P.pd (P.neg.maps.parity i y)) := by
  induction x using P.pos.blocks.all_blocks with
  | zero => simp
  | add x z hx hz => simp only [map_add,inner_add_left,hx,hz]
  | base r hr x hx =>
    induction y using P.neg.blocks.all_blocks with
    | zero => simp
    | add y z hy hz => simp only [map_add,inner_add_right,hy,hz]
    | base u hu y hy =>
      rw [P.pos.maps.parity_on i _ _ (P.pos.part _ hr hx),
        P.neg.maps.parity_on i _ _ (P.neg.part _ hu hy),map_smul,
        real_inner_smul_left, real_inner_smul_right,P.sameOrder]
      by_cases he : r.1 = u.1
      · rw [he]
      · rw [P.orthogonal r hr u hu he _ hx _ hy,mul_zero,mul_zero]

lemma reversed (hl : ∀ s ∈ F, ∀ i ∈ s, l i ≠ 0) : P.G.Reversed P.J := by
  refine ⟨P.pd,P.perfect,P.complementary hl,fun x y => ?_⟩
  change inner ℝ (P.pos.maps.d x) (P.pd y) = inner ℝ x (P.pd (P.neg.maps.d y))
  simp only [StarMaps.d,StarMaps.diff,one_smul,LinearMap.sum_apply,map_sum,
    sum_inner,inner_sum]
  apply sum_congr rfl
  intro i _
  rw [StarMaps.arrow,End.mul_apply,P.pairing,P.signs,← End.mul_apply (P.neg.maps.parity i),
    P.neg.commute_parity]
  rfl
end StarPair
end Speyer
