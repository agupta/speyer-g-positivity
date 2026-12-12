import Speyer.Interfaces
import Speyer.Goals

noncomputable section
namespace Speyer
open Polynomial Matroid
open scoped Classical
variable {α : Type} [Finite α] {g : Matroid α → ℤ[X]} {D : Matroid α → Matroid α → ℤ[X]}

theorem local_positivity (h : ChowKahlerData α) {A : Matroid α}
    (hl : A.Loopless) (hn : A.E.Nonempty) {s} (hs : s ∈ (flats A).fan)
    (ℓ : (α → ℝ) →ₗ[ℝ] ℝ) (he : ℓ (ray A.E) = 0)
    (hz : ∀ i ∈ s, rayValues ℓ i = 0)
    (hg : ∀ i ∉ s, insert i s ∈ (flats A).fan → rayValues ℓ i ≠ 0) :
    ∃ b : ℕ → ℕ, localIndex (starFan (flats A).fan s) (fun u => (flats A).Q (s ∪ u))
        (rank A-1-s.card) (fun i => 0 < rayValues ℓ i) =
      ∑ p ∈ Finset.range (rank A-1-s.card+1), (b p : ℤ[X]) * brick (rank A-1-s.card) p := by
  have ahk := h.stars A hl hn s hs
  let m := (flats A).count s
  obtain ⟨t,ht,hp,hm⟩ := scale_exists (blockClass A s) (rayValues ℓ)
  obtain ⟨W,⟨P⟩⟩ := ahk ℓ he hz hg t ht hp hm
  have hv : ∀ u ∈ starFan (flats A).fan s, ∀ i ∈ u, rayValues ℓ i ≠ 0 := by
    intro u hu i hi
    obtain ⟨hd,hf⟩ := mem_star.mp hu
    exact hg i (Finset.disjoint_left.mp hd.symm hi)
      ((flats A).down _ hf _ (Finset.insert_subset_iff.mpr
        ⟨Finset.mem_union_right _ hi,Finset.subset_union_left⟩))
  refine ⟨multiplicities P.G,?_⟩
  refine Eq.trans ?_ (local_expansion P.G P.J _ m _ (star_down (flats A).down s)
    (flats A).link_size (P.pos.blocks.dimensions _ _ (flats A).link_size P.hilbert)
    (P.reversed hv))
  unfold localIndex
  apply Finset.sum_congr rfl
  intro u hu
  dsimp only
  rw [(flats A).weight_change m (fun u _ => (flats A).hilb_coeff s u) hu]
  rfl

/-- The stronger chamber expansion, indexed by the maximizing support
and the primitive column of its quotient star. -/
theorem vertex_expansion (h : ChowKahlerData α) {A N : Matroid α}
    (he : A.E = N.E) (hl : A.Loopless) (hn : Connected N)
    (B : Basis N) (w : α → ℝ) (hp : Pointed A N B) :
    ∃ b : Finset (Flat A) → ℕ → ℕ,
      (vertex A N B w hp).index (rank A-1) (flats A).Q =
        ∑ s ∈ (flats A).fan, ∑ p ∈ Finset.range (rank A-1-s.card+1),
          (b s p : ℤ[X]) * brick (rank A-1-s.card) p := by
  let C := vertex A N B w hp
  obtain ⟨v,hv,hg⟩ := C.generic_exists
  have aux (s) (hs : s ∈ C.fan) : ∃ b : ℕ → ℕ,
      C.group v (rank A-1) (flats A).Q s =
        ∑ p ∈ Finset.range (rank A-1-s.card+1), (b p : ℤ[X]) * brick (rank A-1-s.card) p := by
    rcases Chart.group_form (m := rank A-1) (flats A).Q hs hg ((flats A).size s hs) with hz|⟨u,hz,hu,hq⟩
    · exact ⟨0,by simp [hz]⟩
    obtain ⟨ℓ,he',hf⟩ := vertex_form he hp w u
    have hform : C.form u = rayValues ℓ := funext hf
    rw [hform] at hz hu hq
    rw [hq]
    exact local_positivity h hl (by rw [he];exact hn.1) hs ℓ he' hz hu
  choose! b hb using aux
  exact ⟨b,(C.partition hv _ _).trans (Finset.sum_congr rfl hb)⟩

theorem vertex_positive (h : ChowKahlerData α) {A N : Matroid α}
    (he : A.E = N.E) (hl : A.Loopless) (hn : Connected N)
    (B : Basis N) (w : α → ℝ) (hp : Pointed A N B) :
    NN ((vertex A N B w hp).index (rank A-1) (flats A).Q) := by
  obtain ⟨b,hb⟩ := vertex_expansion h he hl hn B w hp
  rw [hb]
  exact HasNonnegativeQuotient.sum _ _ fun _ _ => bricks_nn _ _

theorem mixed_positive (h : ChowKahlerData α) (d : ChamberBridgeData g D) :
    MixedPositive D := by
  intro A N he hl hn hk
  obtain ⟨w,hd⟩ := d.chamber A N he hl hn hk
  rw [hd]
  exact HasNonnegativeQuotient.sum _ _ fun B _ => vertex_positive h he hl hn B w (hn.pointed he B)

lemma homogenize_degree (h : ℕ) (p : ℤ[X]) : (homogenize h p).natDegree ≤ h := by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  apply (natDegree_C_mul_le _ _).trans
  unfold brick
  have ha : (1 + X : ℤ[X]).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (by simp) (by simp)
  have hb : ((1 + X : ℤ[X]) ^ (h-k)).natDegree ≤ h-k :=
    natDegree_pow_le.trans ((Nat.mul_le_mul_left _ ha).trans (by simp))
  have := Finset.mem_range.mp hk
  exact natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)

lemma ChamberBridgeData.degree (d : ChamberBridgeData g D) (A N : Matroid α)
    (he : A.E = N.E) (hn : Connected N) (hk : 2 ≤ N.E.ncard) : (D A N).natDegree ≤ rank A - 1 := by
  by_cases hl : A.Loopless
  · obtain ⟨w,hd⟩ := d.chamber A N he hl hn hk
    rw [hd]
    apply natDegree_sum_le_of_forall_le
    intro B _
    unfold Chart.index
    apply natDegree_sum_le_of_forall_le
    intro s _
    split
    · apply natDegree_mul_le.trans
      have hh := homogenize_degree (rank A-1-s.card)
        (Paths.path (flats A).Y (flats A).lo (flats A).hi s)
      simpa [RankedInterval.Q,flats] using hh.trans (Nat.sub_le _ _)
    · simp
  · simp [d.loops _ _ hl]

def ChamberBridgeData.toGraphLiftData (d : ChamberBridgeData g D) : GraphLiftData g D :=
  ⟨d.toGraphProjection,d.degree⟩

end Speyer
