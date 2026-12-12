import Speyer.Polarization

/-! Construction of the bigraded complex and duality under sign reversal. -/
noncomputable section
namespace Speyer
open Module Finset
open scoped Classical
variable {ι V : Type} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {F : Finset (Finset ι)} {h : ℕ} {a l : ι → ℝ} {t : ℝ}

omit [Fintype ι] in
lemma Blocks.slice_le (T : Blocks V F h) {P : Slot ι → Prop} {W : Submodule ℝ V}
    (hw : ∀ r ∈ slots F h, P r → T.B r ≤ W) : T.slice P ≤ W :=
  Finset.sup_le fun r hr => (mem_filter.mp hr).elim (hw r)

namespace Polarized
variable (P : Polarized V F h a l t)

lemma bidegree (b : Bool) (w : ι → ℝ) (p q : ℤ) (x : V) (hx : x ∈ P.blocks.K l p q) :
    P.maps.diff b w x ∈ P.blocks.K l (p + if b then 1 else 0) (q + if b then 0 else 1) := by
  unfold Blocks.K at hx ⊢
  refine P.blocks.per_slice (Q := fun y => P.maps.diff b w y ∈ P.blocks.K l (p + if b then 1 else 0) (q + if b then 0 else 1)) x hx ?_ ?_ ?_
  case refine_2 => simp
  case refine_3 =>
    intro x y hx hy
    rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro r hr he x hx
    rw [StarMaps.diff,LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    rcases P.arrow_on b i hr hx with hz|⟨u,hu,hm,hh⟩
    · rw [hz]; exact Submodule.zero_mem _
    exact P.blocks.include_block hu (by rw [hm.grade.1,hm.grade.2,he.1,he.2];trivial) hh

lemma col_comm (p : ℤ) (x : V) :
    P.maps.d (P.blocks.col l p x) = P.blocks.col l p (P.maps.d x) := by
  induction x using P.blocks.all_blocks with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | base r hr x hx =>
    simp only [StarMaps.d,StarMaps.diff,LinearMap.sum_apply,one_smul,map_sum]
    apply sum_congr rfl
    intro i _
    rw [P.blocks.col_apply _ _ hr hx,apply_ite (P.maps.arrow false i) _ _ _,map_zero]
    rcases P.arrow_on false i hr hx with hz|⟨u,hu,hm,hh⟩
    · simp [hz]
    simp [P.blocks.col_apply _ _ hu hh,hm.grade.1]

def grading : Bigrading P.H P.ops h where
  K := P.blocks.K l
  depth := by
    intro p q
    rw [P.depth]
    apply P.blocks.slice_le
    rintro r hr ⟨hp,hq⟩
    exact P.blocks.include_block hr (by rw [slot_depth _ l,hp,hq])
  support := P.blocks.supported l
  col := P.blocks.col l
  project := by
    intro p q x hx
    rw [P.depth] at hx
    refine P.blocks.per_slice (Q := fun y => P.blocks.col l p y ∈ P.blocks.K l p q) x hx ?_ ?_ ?_
    case refine_2 => simp
    case refine_3 =>
      intro x y hx hy
      rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro r hr he x hx
      rw [P.blocks.col_apply _ _ hr hx]
      split
      next hp =>
        apply P.blocks.include_block hr _ hx
        rw [slot_depth h l r] at he
        exact ⟨hp,by omega⟩
      next => exact Submodule.zero_mem _
  fixed := by
    intro p q x hx
    unfold Blocks.K at hx
    refine P.blocks.per_slice (Q := fun y => P.blocks.col l p y = y) x hx ?_ ?_ ?_
    case refine_2 => simp
    case refine_3 =>
      intro x y hx hy
      rw [map_add,hx,hy]
    · intro r hr he x hx
      rw [P.blocks.col_apply _ _ hr hx,if_pos he.1]
  comm := P.col_comm
  differential := by
    intro p q x hx
    simpa only [Bool.false_eq_true,↓reduceIte,add_zero] using P.bidegree false (fun _ => 1) p q x hx

lemma horizontal (p q : ℤ) (x : V) (hx : x ∈ P.grading.K p q) :
    P.ops.δ x ∈ P.grading.K (p+1) q := by
  simpa only [↓reduceIte,add_zero] using P.bidegree true (perturbed a l t) p q x hx

end Polarized
end Speyer
