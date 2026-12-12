import Speyer.CoordinatePolytope

/-! Construction of the subdivision induced by an independent coordinate face. -/
noncomputable section
namespace Speyer
open Matroid Set
open scoped Classical
variable {α : Type} [Finite α] {M : Matroid α} {J : Set α} {r : ℕ}

lemma Uniform.contract (hu : Uniform M r) (hj : J ⊆ M.E) (hr : J.ncard ≤ r) :
    M.Indep J ∧ Uniform (M ／ J) (r-J.ncard) := by
  have he : rk M J = J.ncard := (hu J hj).trans (min_eq_left hr)
  constructor
  · obtain ⟨U,hU⟩ := M.exists_isBasis J hj
    have hh := eq_of_subset_of_ncard_le hU.subset ((rk_basis hU).symm.trans he).ge
    exact hh ▸ hU.indep
  intro S hs
  have hh := rk_con M hj hs
  have hd : Disjoint S J := Disjoint.mono_left hs disjoint_sdiff_left
  rw [he,hu _ (union_subset (hs.trans diff_subset) hj),ncard_union_eq hd] at hh
  omega

lemma con_rank (hi : M.Indep J) : rank (M ／ J) + J.ncard = rank M := by
  have hh := rk_con M hi.subset_ground (Subset.rfl : M.E \ J ⊆ M.E \ J)
  rw [diff_union_of_subset hi.subset_ground,rk_basis hi.isBasis_self] at hh
  exact hh

namespace Subdivision

theorem induced (s : Subdivision M) (hi : M.Indep J) :
    ∃ t : Subdivision (M ／ J), ∀ Q ∈ s.cells, J ⊆ Q.coloops → Q ＼ J ∈ t.cells := by
  let C := (s.cells.filter fun Q => J ⊆ Q.coloops).image (fun Q => Q ／ J)
  have mem (Q) : Q ∈ C ↔ ∃ P ∈ s.cells, J ⊆ P.coloops ∧ P ／ J = Q := by
    simp [C,and_assoc]
  have ground (Q) (hq : Q ∈ C) : Q.E = (M ／ J).E := by
    obtain ⟨P,hp,_,rfl⟩ := (mem _).mp hq
    simp [s.ground _ hp]
  have sameRank (Q) (hq : Q ∈ C) : rank Q = rank (M ／ J) := by
    obtain ⟨P,hp,hj,rfl⟩ := (mem _).mp hq
    apply Nat.add_right_cancel (m := J.ncard)
    rw [con_rank (coloop_indep hj),con_rank hi,s.sameRank _ hp]
  have cover : ⋃ Q ∈ C, basePolytope Q = basePolytope (M ／ J) := by
    ext x
    rw [mem_iUnion₂]
    constructor
    · rintro ⟨Q,hq,hx⟩
      obtain ⟨P,hp,hj,rfl⟩ := (mem _).mp hq
      obtain ⟨hx,he⟩ := lift_polytope (coloop_indep hj) hx
      have hy : x + ray J ∈ basePolytope M := by
        rw [← s.cover]; exact mem_iUnion₂.mpr ⟨P,hp,hx⟩
      simpa only [add_sub_cancel_right] using (polytope_on_face hy he).2
    · intro hx
      obtain ⟨hx,he⟩ := lift_polytope hi hx
      rw [← s.cover] at hx
      obtain ⟨P,hp,hy⟩ := mem_iUnion₂.mp hx
      obtain ⟨hj,hz⟩ := polytope_on_face hy he
      refine ⟨P ／ J,(mem _).mpr ⟨_,s.closed P hp _ (coordinate_face hj),
        restore_coloops _,restore_contract _⟩,?_⟩
      simpa only [add_sub_cancel_right] using hz
  have closed (P) (hp : P ∈ C) (Q) (hf : Face Q P) : Q ∈ C := by
    obtain ⟨R,hr,hj,rfl⟩ := (mem _).mp hp
    have hd : Disjoint Q.E J := by rw [hf.1]; exact disjoint_sdiff_left
    exact (mem _).mpr ⟨_,s.closed _ hr _ (restore_face hj hf hd),restore_coloops hd,
      restore_contract hd⟩
  have meets (P) (hp : P ∈ C) (Q) (hq : Q ∈ C)
      (hx : (basePolytope P ∩ basePolytope Q).Nonempty) :
      ∃ R ∈ C, Face R P ∧ Face R Q ∧ basePolytope P ∩ basePolytope Q = basePolytope R := by
    obtain ⟨P,hP,h₁,rfl⟩ := (mem _).mp hp
    obtain ⟨Q,hQ,h₂,rfl⟩ := (mem _).mp hq
    obtain ⟨x,hx,hy⟩ := hx
    obtain ⟨R,hr,hf,hg,he⟩ := s.meets _ hP _ hQ
      ⟨x + ray J,(contracted_iff h₁).mp hx,(contracted_iff h₂).mp hy⟩
    have h₃ := hf.coloops h₁
    refine ⟨R ／ J,(mem _).mpr ⟨R,hr,h₃,rfl⟩,hf.contract h₁,hg.contract h₂,?_⟩
    ext z
    rw [mem_inter_iff,contracted_iff h₁,contracted_iff h₂,contracted_iff h₃,← he,mem_inter_iff]
  refine ⟨⟨C,ground,sameRank,cover,closed,meets⟩,?_⟩
  intro Q hq hj
  rw [← contract_eq_delete_of_subset_coloops hj]
  exact (mem _).mpr ⟨Q,hq,hj,rfl⟩

end Subdivision
end Speyer
