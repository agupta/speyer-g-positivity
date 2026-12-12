import Speyer.Interfaces
import Speyer.Polynomial
import Speyer.Components
import Speyer.Goals

noncomputable section
namespace Speyer
open Matroid Polynomial Set
variable {α : Type} [Finite α] {g : Matroid α → ℤ[X]} {D : Matroid α → Matroid α → ℤ[X]}
  {M K : Matroid α}

lemma GraphLiftData.delete (d : GraphLiftData g D) (pos : MixedPositive D)
    (h : Connected M) {e} (he : e ∈ M.E) (hc : Connected (M ＼ {e}))
    (hn : 2 ≤ (M ＼ {e}).E.ncard) : HasNonnegativeQuotient (g M - g (M ＼ {e})) factor := by
  obtain ⟨h₁,h₂⟩ := h.drop he hc.1
  have h₃ : rank (M ＼ {e}) = rank M := (rk_del _ Subset.rfl).trans h₂
  have hj := d.jump M e he h hc hn
  rw [Z, Z, h₃] at hj
  apply reverse_jump hj
  by_cases hl : (M ／ {e}).Loopless
  · have hs := singleton_subset_iff.mpr he
    have hr := rk_con M hs (Subset.rfl : M.E \ {e} ⊆ M.E \ {e})
    rw [diff_union_of_subset hs, ← rank,h₁] at hr
    change rank (M ／ {e}) + 1 = rank M at hr
    obtain ⟨x,hx⟩ := hc.1
    have hx' := rk_mono (M ／ {e}) (singleton_subset_iff.mpr
      (show x ∈ (M ／ {e}).E from hx))
    have hx'' : rk (M ／ {e}) {x} = 1 := by
      rw [rk, (loopless_iff_forall_isNonloop.mp hl x hx).eRk_eq]; rfl
    change rk (M ／ {e}) {x} ≤ rank (M ／ {e}) at hx'
    have hb := d.degree (M ／ {e}) (M ＼ {e}) rfl hc hn
    exact Or.inr ⟨by omega,by omega,pos _ _ rfl hl hc hn⟩
  · exact Or.inl (d.loops _ _ hl)

lemma step_monotone (d : GraphLiftData g D) (pos : MixedPositive D)
    (dual : ∀ M, g M✶ = g M) (hs : Step M K) (hn : 2 ≤ K.E.ncard) :
    HasNonnegativeQuotient (g M - g K) factor := by
  obtain ⟨h,hc,e,he,rfl|rfl⟩ := hs
  · exact d.delete pos h he hc hn
  · have hh := hc.dual
    rw [dual_contract] at hh
    have hd := d.delete pos h.dual he hh hn
    rwa [dual, ← dual_contract, dual] at hd

theorem minorMonotone_of_mixed (d : GraphLiftData g D) (pos : MixedPositive D)
    (dual : ∀ M, g M✶ = g M) : MinorMonotone g := by
  intro M K h hc hk hn
  have chain := connected_minor_chain h hc hk
  clear h hc hk
  induction chain with
  | refl => rw [sub_self]; exact HasNonnegativeQuotient.zero _
  | tail _ hs ih =>
    exact (ih (hn.trans (ncard_le_ncard hs.minor.subset))).trans_diff
      (step_monotone d pos dual hs hn)

/-- The diagonal route to A uses no graph jumps, minor monotonicity,
uniform evaluations or covaluation. -/
theorem positive_of_diagonal (pos : MixedPositive D)
    (diag : ∀ M, Connected M → 2 ≤ M.E.ncard → Z g M = D M M)
    (vanishes : ∀ M, ¬ Clean M → g M = 0)
    (product : ∀ M, Clean M → g M = ∏ S ∈ components M, g (M ↾ S)) : Positive g := by
  intro M
  by_cases h : Clean M
  · rw [product M h]
    apply HasNonnegativeQuotient.prod
    intro S hs
    have hc := (mem_components.mp hs).2.1
    have hn : 2 ≤ (M ↾ S).E.ncard := component_size h hs
    obtain ⟨p,hp⟩ := pos _ _ rfl (hc.loopless hn) hc hn
    rw [← diag _ hc hn,Z] at hp
    refine ⟨p.reflect (rank (M ↾ S)),?_⟩
    have hh := congrArg (reflect (rank (M ↾ S))) hp
    simpa only [reflect_reflect,one_mul,reflect_map] using hh
  · rw [vanishes M h]; exact HasNonnegativeQuotient.zero _

lemma connected_excess (s : PolynomialLaws g) (mono : MinorMonotone g)
    (h : Connected M) (hn : 2 ≤ M.E.ncard) :
    HasNonnegativeQuotient (g M - X) factor := by
  obtain ⟨K,hk,hc,hn⟩ := connected_pair h hn
  simpa only [s.seriesParallel K (.pair K hc hn)] using mono M K h hc hk hn.ge

lemma connected_positive (s : PolynomialLaws g) (mono : MinorMonotone g)
    (h : Connected M) (hn : 2 ≤ M.E.ncard) : NN (g M) := by
  have hx : NN X := ⟨X, by simp⟩
  simpa using (connected_excess s mono h hn).of_factor.add hx

theorem positive_of_minorMonotone (s : PolynomialLaws g) (mono : MinorMonotone g) :
    Positive g := by
  intro M
  by_cases h : Clean M
  · rw [s.product M h]
    exact HasNonnegativeQuotient.prod _ _ fun _ he =>
      connected_positive s mono (mem_components.mp he).2.1 (component_size h he)
  · rw [s.vanishes M h]; exact HasNonnegativeQuotient.zero _

lemma eq_X_of_minor (s : PolynomialLaws g) (mono : MinorMonotone g)
    (h : Connected M) (hp : SeriesParallel M) (hc : Connected K) (hk : K ≤m M)
    (hn : 2 ≤ K.E.ncard) : g K = X := by
  have hh := mono M K h hc hk hn
  rw [s.seriesParallel _ hp] at hh
  exact Polynomial.ext fun i => le_antisymm (hh.coeff_le i)
    ((connected_excess s mono hc hn).coeff_le i)

end Speyer

namespace Speyer
open Polynomial Matroid
variable {α : Type} [Finite α] {g : Matroid α → ℤ[X]} {M : Matroid α}

lemma beta_lower (s : PolynomialLaws g) (mono : MinorMonotone g)
    (h : Connected M) (hn : 2 ≤ M.E.ncard) : 1 ≤ (g M).coeff 1 := by
  simpa using (connected_excess s mono h hn).coeff_le 1

lemma beta_one_iff (s : PolynomialLaws g) (h : Connected M) (hn : 2 ≤ M.E.ncard) :
    (g M).coeff 1 = 1 ↔ SeriesParallel M :=
  ⟨s.classify _ h hn, fun hp => by simp [s.seriesParallel _ hp]⟩

lemma seriesParallel_iff (s : PolynomialLaws g) (h : Connected M) (hn : 2 ≤ M.E.ncard) :
    SeriesParallel M ↔ g M = X :=
  ⟨s.seriesParallel M,fun he => s.classify _ h hn (by simp [he])⟩

end Speyer
