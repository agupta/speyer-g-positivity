import Speyer.Induced
import Speyer.TheoremB
import Speyer.Coloops

noncomputable section
namespace Speyer
open Polynomial Matroid Finset
open scoped Classical

lemma B_choose {r n i : ℕ} (hi : 1 ≤ i) (hir : i ≤ r) (hr : r < n) :
    B r n i = (n-i-1).choose (r-i) * (n-r-1).choose (i-1) := by
  unfold B
  by_cases h : i ≤ n - r
  · rw [if_pos ⟨hi,hir,h⟩]
    have a := Nat.choose_mul_factorial_mul_factorial (show r-i ≤ n-i-1 by omega)
    have b := Nat.choose_mul_factorial_mul_factorial (show i-1 ≤ n-r-1 by omega)
    rw [show n-i-1-(r-i) = n-r-1 by omega] at a
    rw [show n-r-1-(i-1) = n-r-i by omega] at b
    apply Nat.div_eq_of_eq_mul_left (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _)
      (Nat.factorial_pos _)) (Nat.factorial_pos _))
    rw [← a,← b]
    ring
  · rw [if_neg (by tauto), Nat.choose_eq_zero_of_lt (show n-r-1 < i-1 by omega),mul_zero]

theorem total_vandermonde {r n i : ℕ} (hi : 1 ≤ i) (hir : i ≤ r) (hr : r < n) :
    (∑ j ∈ range i, n.choose j * B (r-j) (n-j) (i-j)) =
      (n-i-1).choose (r-i) * (2*n-r-1).choose (i-1) := by
  rw [show 2*n-r-1 = n + (n-r-1) by omega, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, show (i-1).succ = i by omega, mul_sum]
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  rw [B_choose (by omega) (by omega) (by omega),
    show n-j-(i-j)-1 = n-i-1 by omega,show r-j-(i-j) = r-i by omega,
    show n-j-(r-j)-1 = n-r-1 by omega,show i-j-1 = i-1-j by omega]
  ring

variable {α : Type} [Finite α] {g : Matroid α → ℤ[X]} {M : Matroid α} {r i : ℕ}

namespace Subdivision

def looplessCells (s : Subdivision M) (i : ℕ) :=
  s.cells.filter fun Q => Q.Loopless ∧ c Q = i

def coloopsOf (Q : Matroid α) := Q.coloops.toFinite.toFinset

omit [Finite α] in
lemma delete_inj_coloops {P Q : Matroid α} {J : Set α}
    (hp : P.coloops = J) (hq : Q.coloops = J) (he : P.E = Q.E)
    (hd : P ＼ J = Q ＼ J) : P = Q := by
  have hh (L : Matroid α) (hl : L.coloops = J) (I : Set α) :
      L.IsBase I ↔ J ⊆ I ∧ (L ＼ J).IsBase (I \ J) := by
    have hc : J ⊆ L.coloops := hl.symm.subset
    rw [← contract_eq_delete_of_subset_coloops hc,
      (show L.Indep J from (by rw [← hl]; exact L.coloops_indep)).contract_isBase_iff]
    constructor
    · intro hi
      have hs : J ⊆ I := fun _ h => isColoop_iff_forall_mem_isBase.mp (hc h) hi
      exact ⟨hs,by simpa [Set.diff_union_of_subset hs,Set.union_diff_cancel hs,
        Set.disjoint_sdiff_left,Set.disjoint_sdiff_right]⟩
    · rintro ⟨hs,hi⟩
      simpa [Set.diff_union_of_subset hs,Set.union_diff_cancel hs] using hi.1
  exact ext_isBase he fun I _ => by rw [hh _ hp,hh _ hq,hd]

theorem totalFaces (s : Subdivision M) (unif : Uniform M r)
    (d : PolynomialLaws g) (mono : MinorMonotone g)
    (hi : 1 ≤ i) (hir : i ≤ r) (hr : r < M.E.ncard) :
    (s.looplessCells i).card ≤ (M.E.ncard-i-1).choose (r-i) *
      (2*M.E.ncard-r-1).choose (i-1) := by
  rw [← total_vandermonde hi hir hr]
  have hh (Q) (hq : Q ∈ s.looplessCells i) := mem_filter.mp hq
  have hm : Set.MapsTo (fun Q : Matroid α => (coloopsOf Q).card) ↑(s.looplessCells i) ↑(range i) := by
    intro Q hQ
    obtain ⟨hQ,_,hc⟩ := hh Q hQ
    have hu : rank M = r := (unif _ Set.Subset.rfl).trans (min_eq_right hr.le)
    have hlt : rank Q < Q.E.ncard := by rw [s.sameRank Q hQ,s.ground Q hQ,hu];exact hr
    have hcol := coloops_lt hlt
    rw [Set.ncard_eq_toFinset_card Q.coloops,hc] at hcol
    exact mem_range.mpr hcol
  rw [card_eq_sum_card_fiberwise hm]
  apply sum_le_sum
  intro j hj
  have hj' := mem_range.mp hj
  let T := (s.looplessCells i).filter fun Q => (coloopsOf Q).card = j
  let E := M.E.toFinite.toFinset
  have hg (Q) (hQ : Q ∈ T) := (hh Q (mem_filter.mp hQ).1)
  have hc : Set.MapsTo (coloopsOf (α := α)) ↑T ↑(E.powersetCard j) := by
    intro Q hQ
    refine mem_powersetCard.mpr ⟨?_,(mem_filter.mp hQ).2⟩
    intro x hx
    have h : Q.IsColoop x := (Q.coloops.toFinite.mem_toFinset).mp hx
    exact (M.E.toFinite.mem_toFinset).mpr ((s.ground Q (hg _ hQ).1) ▸ h.mem_ground)
  rw [card_eq_sum_card_fiberwise hc,Set.ncard_eq_toFinset_card M.E,← card_powersetCard,
    ← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro J hJ
  obtain ⟨hs,hj⟩ := mem_powersetCard.mp hJ
  have he : (J : Set α) ⊆ M.E := fun _ h => M.E.toFinite.mem_toFinset.mp (hs h)
  have hcard : (J : Set α).ncard = j := by rw [Set.ncard_coe_finset,hj]
  have hn : (M ／ (J : Set α)).E.ncard = M.E.ncard - j := by
    rw [Matroid.contract_ground,Set.ncard_diff he,hcard]
  obtain ⟨hind,hu⟩ := unif.contract he (by omega)
  rw [hcard] at hu
  obtain ⟨t,hq⟩ := s.induced hind
  have hb := (t.faceBounds_of_minorMonotone d mono hu (by omega) (by omega)).bound (i-j)
  rw [hn,Set.ncard_eq_toFinset_card M.E] at hb
  refine le_trans ?_ hb
  apply card_le_card_of_injOn (fun Q => Q ＼ (J : Set α))
  · intro Q hQ
    obtain ⟨hQ,hc⟩ := mem_filter.mp hQ
    obtain ⟨hs,hl,hc'⟩ := hg _ hQ
    have heq : (J : Set α) = Q.coloops := by rw [← hc];simp [coloopsOf]
    have ht := hq Q hs heq.subset
    have hd := count_delete_coloops heq.subset
    rw [Set.ncard_coe_finset,hj] at hd
    have hclean : Clean (Q ＼ (J : Set α)) := by rw [heq]; exact clean_delete_coloops hl
    exact mem_filter.mpr ⟨interior_of_clean hu (by omega) ht hclean,by dsimp only; omega⟩
  · intro P hp Q hq hd
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    obtain ⟨hq,hq'⟩ := mem_filter.mp hq
    apply delete_inj_coloops _ _ ((s.ground _ (hg _ hp).1).trans (s.ground _ (hg _ hq).1).symm) hd
    · rw [← hp']; simp [coloopsOf]
    · rw [← hq']; simp [coloopsOf]

end Subdivision
end Speyer
