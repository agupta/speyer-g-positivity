import Speyer.Interfaces
import Speyer.Components

/-! The two-element normalization and the graph jump already force
the series-parallel value, by deletion and duality. -/
noncomputable section
namespace Speyer
open Polynomial Matroid Set
variable {α : Type} [Finite α] {M : Matroid α} {e f : α}
    {g : Matroid α → ℤ[X]} {D : Matroid α → Matroid α → ℤ[X]}

omit [Finite α] in
lemma parallel_loop (hn : e ≠ f) (hc : M.IsCircuit {e,f}) : (M ／ {e}).IsLoop f := by
  have hh := hc.contractElem_isCircuit (nontrivial_pair hn) (mem_insert e {f})
  rw [show ({e,f} : Set α) \ {e} = {f} by
    ext x;by_cases hx : x = e <;> simp [hx,hn],singleton_isCircuit] at hh
  exact hh

lemma parallel_connected (hn : e ≠ f) (hc : M.IsCircuit {e,f})
    (hd : Connected (M ＼ {e})) : Connected M := by
  have he := hc.subset_ground (mem_insert e {f})
  have hf : f ∈ M.E \ {e} := ⟨hc.subset_ground (by simp),Ne.symm hn⟩
  have hm : M.E.Nonempty := ⟨e,he⟩
  by_contra h
  obtain ⟨S,hs,hS,hT,ha⟩ := exists_cut hm h
  have h₁ : rk M {f} = 1 := by
    rw [rk,(hc.isNonloop_of_mem (nontrivial_pair hn) (show f ∈ ({e,f}:Set α) by simp)).eRk_eq]
    rfl
  have h₂ := rk_con M (singleton_subset_iff.mpr he) (singleton_subset_iff.mpr hf)
  rw [show ({f} : Set α) ∪ {e} = {e,f} by ext; simp,
    show rk (M ／ {e}) {f} = 0 by simp [rk,(parallel_loop hn hc).eRk_eq]] at h₂
  have aux (U : Set α) (hv : (M.E \ U).Nonempty)
      (hk : Cut M U) (hu' : M.E \ {e} ⊆ U) : False := by
    have hne : e ∉ U := by
      obtain ⟨x,hx,hx'⟩ := hv
      by_cases he' : x = e
      · exact he' ▸ hx'
      exact (hx' (hu' ⟨hx,he'⟩)).elim
    have hf' := hu' hf
    have hr := hk {e,f} hc.subset_ground
    rw [show ({e,f} : Set α) ∩ U = {f} by
          clear * - hne hf' hn; ext x; by_cases hx : x = e <;> by_cases hy : x = f <;> simp_all,
        show ({e,f} : Set α) \ U = {e} by
          clear * - hne hf' hn; ext x; by_cases hx : x = e <;> by_cases hy : x = f <;> simp_all] at hr
    omega
  have hd' : M ＼ {e} ≤m M := ⟨∅,{e},by simp⟩
  rcases ha.side hd' hd with h|h
  · exact aux S hT ha h
  · exact aux (M.E \ S) (by rwa [diff_diff_cancel_left hs]) ha.compl h

lemma Connected.uniform_pair (hc : Connected M) (hn : M.E.ncard = 2) : Uniform M 1 := by
  obtain ⟨e,he⟩ := hc.1
  have hh := ncard_diff_singleton_add_one he
  obtain ⟨f,hf⟩ := ncard_eq_one.mp (show (M.E \ {e}).ncard = 1 by omega)
  have he' := (hc.drop he (by rw [hf];simp)).2
  rw [hf] at he'
  have hu := rk_singleton M f
  intro S hs
  rcases S.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · simp
  have h₁ := rk_mono M (singleton_subset_iff.mpr hx)
  have h₂ := ncard_diff_singleton_add_one (hs hx)
  have h₃ := (hc.drop (hs hx) ((ncard_pos).mp (by omega))).1
  have h₄ : rk M S ≤ rank M := rk_mono M hs
  have h₅ := ncard_diff_singleton_add_one hx
  omega

lemma uniform_pair_value : uniformPoly 1 2 = X := by
  norm_num [uniformPoly,B,Finset.sum_range_succ,Nat.factorial]

lemma GraphProjection.parallel (d : GraphProjection g D) (hn : e ≠ f) (hc : M.IsCircuit {e,f})
    (hd : Connected (M ＼ {e})) (hs : 2 ≤ (M ＼ {e}).E.ncard) : g M = g (M ＼ {e}) := by
  have he := hc.subset_ground (mem_insert e {f})
  have h := parallel_connected hn hc hd
  have hj := d.jump M e he h hd hs
  have hl := parallel_loop hn hc
  have hr : rank (M ＼ {e}) = rank M := (rk_del _ Subset.rfl).trans (h.drop he hd.1).2
  rw [d.loops _ _ (fun h => loopless_iff_forall_not_isLoop.mp h _ hl.mem_ground hl),
    mul_zero,Z,Z,hr,← reflect_sub,reflect_eq_zero_iff,sub_eq_zero] at hj
  exact hj

theorem series_parallel_value (s : SubdivisionData g) (d : GraphProjection g D)
    (hp : SeriesParallel M) : Connected M ∧ 2 ≤ M.E.ncard ∧ g M = X := by
  induction hp with
  | pair M hc hn =>
    exact ⟨hc,hn.ge,by rw [s.uniform M 1 (hc.uniform_pair hn) (by decide) (by omega),
      hn,uniform_pair_value]⟩
  | parallel M e f hn hc _ ih =>
    obtain ⟨hd,hs,hg⟩ := ih
    exact ⟨parallel_connected hn hc hd,hs.trans (ncard_le_ncard diff_subset),
      (d.parallel hn hc hd hs).trans hg⟩
  | series M e f hn hc _ ih =>
    obtain ⟨hd,hs,hg⟩ := ih
    have hh := hd.dual
    rw [dual_contract] at hh
    have he := d.parallel hn hc hh hs
    rw [s.dual,← dual_contract,s.dual] at he
    exact ⟨by simpa using (parallel_connected hn hc hh).dual,
      hs.trans (ncard_le_ncard diff_subset),he.trans hg⟩

def SubdivisionData.laws (s : SubdivisionData g) (d : GraphProjection g D) : PolynomialLaws g :=
  ⟨s,fun _ h => (series_parallel_value s d h).2.2⟩

end Speyer
