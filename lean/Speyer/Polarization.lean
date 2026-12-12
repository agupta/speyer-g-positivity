import Speyer.Arrows

/-! The ample operator is fixed. Scaling a linear relation sufficiently
far preserves all the prescribed nonzero ray signs. -/
noncomputable section
namespace Speyer
open Module Finset
open scoped Classical
variable {ι V : Type} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def perturbed (a l : ι → ℝ) (t : ℝ) (i : ι) := a i + t * l i

def Preserves (a l : ι → ℝ) (t : ℝ) :=
  ∀ i, l i ≠ 0 → 0 < perturbed a l t i * l i

lemma scale_exists (a l : ι → ℝ) :
    ∃ t : ℝ, 0 < t ∧ Preserves a l t ∧ Preserves a (-l) t := by
  obtain ⟨b,hb⟩ := (Set.finite_range (fun i => |a i / l i|)).bddAbove
  let t := max b 0 + 1
  have ht : b < t := by unfold t; linarith [le_max_left b (0 : ℝ)]
  have he (i) : -t < a i / l i ∧ a i / l i < t :=
    abs_lt.mp (lt_of_le_of_lt (hb (Set.mem_range_self i)) ht)
  refine ⟨t,by unfold t; linarith [le_max_right b (0:ℝ)],?_,?_⟩
  · intro i hi
    have hh := mul_pos (sub_pos.mpr (he i).1) (sq_pos_of_ne_zero hi)
    unfold perturbed
    convert hh using 1
    field_simp
    ring
  · intro i hi
    simp only [Pi.neg_apply,neg_ne_zero] at hi
    have hh := mul_pos (sub_pos.mpr (he i).2) (sq_pos_of_ne_zero hi)
    unfold perturbed
    rw [Pi.neg_apply]
    convert hh using 1
    field_simp
    ring

/-- A direct sum of graded stars with the ordinary degree pairing and
its primitive normalization. The transpose field concerns the unweighted
restriction and Gysin maps, before the signs are inserted. -/
structure Polarized (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (F : Finset (Finset ι)) (h : ℕ) (a l : ι → ℝ) (t : ℝ) where
  blocks : Blocks V F h
  maps : StarMaps ι V
  H : Lefschetz V
  part : ∀ r ∈ slots F h, blocks.B r ≤ maps.piece r.1
  depth : ∀ n, H.D n = blocks.slice (fun r => depthIndex h r = n)
  action : ∀ b i r, r ∈ slots F h → ∀ x ∈ blocks.B r, maps.move b i x ≠ 0 →
    l i ≠ 0 ∧ ∃ u ∈ slots F h, Move b l i r u ∧ maps.move b i x ∈ blocks.B u
  ample : maps.classOp a = H.L
  linear : maps.classOp l = 0
  raw : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  disjoint : ∀ r ∈ slots F h, ∀ u ∈ slots F h, r.1 ≠ u.1 →
    ∀ x ∈ blocks.B r, ∀ y ∈ blocks.B u, raw x y = 0
  degree : ∀ r ∈ slots F h, ∀ x ∈ blocks.B r, ∀ y,
    H.degree x y = weight l (perturbed a l t) r * raw x y
  transposeRaw : ∀ i x y, raw (maps.move false i x) y = raw x (maps.move true i y)
  preserves : Preserves a l t

namespace Polarized
variable {F : Finset (Finset ι)} {h : ℕ} {a l : ι → ℝ} {t : ℝ} (P : Polarized V F h a l t)

lemma twice (b : Bool) (i : ι) : P.maps.move b i * P.maps.move b i = 0 := by
  ext x
  induction x using P.blocks.all_blocks with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | base r hr x hx =>
    rw [End.mul_apply,LinearMap.zero_apply]
    by_cases hz : P.maps.move b i x = 0
    · rw [hz,map_zero]
    obtain ⟨_,u,hu,hm,hh⟩ := P.action _ _ _ hr _ hx hz
    by_contra hn
    obtain ⟨_,_,_,hn,_⟩ := P.action _ _ _ hu _ hh hn
    exact hm.no_repeat hn

lemma weighted (i : ι) (x y : V) :
    P.H.degree (P.maps.move false i x) y =
      perturbed a l t i * P.H.degree x (P.maps.move true i y) := by
  induction x using P.blocks.all_blocks with
  | zero => simp
  | add x z hx hz => simp only [map_add,LinearMap.add_apply,hx,hz,mul_add]
  | base r hr x hx =>
    rw [P.degree _ hr _ hx,← P.transposeRaw]
    by_cases hz : P.maps.move false i x = 0
    · simp [hz]
    obtain ⟨hl,u,hu,hm,hh⟩ := P.action _ _ _ hr _ hx hz
    have hc := left_ne_zero_of_mul (P.preserves i hl).ne'
    rw [P.degree _ hu _ hh,hm.ratio _ hc,mul_assoc]

lemma paritySelf (i : ι) (x y : V) :
    P.H.degree (P.maps.parity i x) y = P.H.degree x (P.maps.parity i y) := by
  induction x using P.blocks.all_blocks with
  | zero => simp
  | add x z hx hz => simp only [map_add,LinearMap.add_apply,hx,hz]
  | base r hr x hx =>
    induction y using P.blocks.all_blocks with
    | zero => simp
    | add y z hy hz => simp only [map_add,hy,hz]
    | base u hu y hy =>
      rw [P.maps.parity_on i _ _ (P.part _ hr hx),P.maps.parity_on i _ _ (P.part _ hu hy),
        map_smul,LinearMap.smul_apply,map_smul]
      by_cases he : r.1 = u.1
      · rw [he]
      · rw [P.degree _ hr _ hx,P.disjoint r hr u hu he _ hx _ hy,mul_zero,smul_zero,smul_zero]

lemma arrow_on (b : Bool) (i : ι) {r : Slot ι} (hr : r ∈ slots F h)
    {x : V} (hx : x ∈ P.blocks.B r) :
    P.maps.arrow b i x = 0 ∨ ∃ u ∈ slots F h, Move b l i r u ∧
      P.maps.arrow b i x ∈ P.blocks.B u := by
  rw [StarMaps.arrow,End.mul_apply,P.maps.parity_on i _ _ (P.part _ hr hx),map_smul]
  by_cases hz : P.maps.move b i x = 0
  · exact Or.inl (by rw [hz,smul_zero])
  obtain ⟨_,u,hu,hm,hh⟩ := P.action _ _ _ hr _ hx hz
  exact Or.inr ⟨u,hu,hm,(P.blocks.B u).smul_mem _ hh⟩

lemma degree_diff (b : Bool) (w : ι → ℝ) (n) (x) (hx : x ∈ P.H.D n) :
    P.maps.diff b w x ∈ P.H.D (n-1) := by
  rw [P.depth] at hx ⊢
  refine P.blocks.per_slice (Q := fun y => P.maps.diff b w y ∈ P.blocks.slice (fun r => depthIndex h r = n-1)) x hx ?_ ?_ ?_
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
    exact P.blocks.include_block hu (by rw [hm.depth,he]) hh

lemma class_eq : P.maps.classOp (perturbed a l t) = P.H.L := by
  unfold StarMaps.classOp perturbed
  simp only [add_smul,mul_smul,sum_add_distrib,← Finset.smul_sum]
  change P.maps.classOp a + t • P.maps.classOp l = _
  rw [P.linear,P.ample,smul_zero,add_zero]

lemma commute_parity (b : Bool) (i : ι) :
    P.maps.parity i * P.maps.move b i = P.maps.move b i * P.maps.parity i := by
  apply P.maps.total
  intro s x hx
  rw [End.mul_apply,End.mul_apply,P.maps.parity_on i _ _ (P.maps.target b i s x hx),
    P.maps.parity_on i _ _ hx,sign_toggle,if_neg (lt_irrefl _),one_mul,map_smul]

lemma transpose (x y : V) :
    P.H.degree (P.maps.d x) y = P.H.degree x (P.maps.delta (perturbed a l t) y) := by
  simp only [StarMaps.d,StarMaps.delta,StarMaps.diff,one_smul,LinearMap.sum_apply,
    map_sum,LinearMap.smul_apply,map_smul,smul_eq_mul]
  apply sum_congr rfl
  intro i _
  rw [StarMaps.arrow,End.mul_apply,P.weighted,P.paritySelf,← End.mul_apply,
    P.commute_parity]
  rfl

def ops : Operators P.H where
  d := P.maps.d
  δ := P.maps.delta (perturbed a l t)
  up := P.degree_diff _ _
  across := P.degree_diff _ _
  dd := P.maps.d_sq (P.twice false)
  δδ := P.maps.delta_sq _ (P.twice true)
  homotopy := (P.maps.homotopy _).trans P.class_eq
  transpose := P.transpose

end Polarized
end Speyer
