import Speyer.Excess
import Speyer.Subdivision
import Speyer.Purity

noncomputable section
namespace Speyer
open Polynomial Matroid
open scoped Classical
variable {α : Type} [Finite α] {g : Matroid α → ℤ[X]} {M : Matroid α} {r : ℕ}

namespace Subdivision
variable (s : Subdivision M) (d : PolynomialLaws g) (mono : MinorMonotone g)
include d mono

theorem alternating (h : Connected M) (hn : 2 ≤ M.E.ncard) :
    HasNonnegativeQuotient (g M - s.facePoly) factor := by
  rw [d.covaluative M s,facePoly,← Finset.sum_sub_distrib]
  exact HasNonnegativeQuotient.sum _ _ fun Q hq =>
    cell_excess d mono (interior_clean h hn hq) (by rw [s.ground _ (in_cells hq)]; exact h.1)

theorem maximal_of_linear (h : Connected M) (hn : 2 ≤ M.E.ncard)
    (eq : (s.f 1 : ℤ) = (g M).coeff 1) : ∀ P ∈ s.maximal, SeriesParallel P := by
  rw [← s.face_coeff,facePoly,d.covaluative M s,finset_sum_coeff,finset_sum_coeff] at eq
  have hh (Q) (hq : Q ∈ s.interior) :
      ((X : ℤ[X]) ^ c Q).coeff 1 ≤ (g Q).coeff 1 :=
    (cell_excess d mono (interior_clean h hn hq)
      (by rw [s.ground _ (in_cells hq)]; exact h.1)).coeff_le 1
  intro P hp
  have hc := max_connected h hp
  have hP := max_interior h hp
  have hsize : 2 ≤ P.E.ncard := by rw [s.ground _ (in_cells hP)]; exact hn
  apply d.classify P hc hsize
  have he := (Finset.sum_eq_sum_iff_of_le hh).mp eq P hP
  simpa [hc.count] using he.symm

theorem exact_of_maximal (h : Connected M) (hn : 2 ≤ M.E.ncard)
    (hp : ∀ P ∈ s.maximal, SeriesParallel P) : s.facePoly = g M := by
  rw [facePoly,d.covaluative M s]
  apply Finset.sum_congr rfl
  intro Q hQ
  obtain ⟨P,hP,hF,hc⟩ := pure_of_connected h s.cells s.ground s.cover s.meets Q (in_cells hQ)
  have he : P ∈ s.maximal := Finset.mem_filter.mpr ⟨hP,hc⟩
  have clean := interior_clean h hn hQ
  rw [d.product _ clean]
  exact (Finset.prod_eq_pow_card fun S hS =>
    eq_X_of_minor d mono (max_connected h he) (hp P he) (mem_components.mp hS).2.1
      (hF.component_minor hS) (component_size clean hS)).symm

theorem faceBounds_of_minorMonotone (hu : Uniform M r) (hr : 0 < r)
    (hn : r < M.E.ncard) : FaceBounds s r := by
  have h := hu.connected hr hn
  have hsize : 2 ≤ M.E.ncard := by omega
  have he (i) : (g M).coeff i = B r M.E.ncard i := by
    rw [d.uniform M r hu hr hn,uniform_coeff]
  have ha := s.alternating d mono h hsize
  have fwd (eq : s.f 1 = B r M.E.ncard 1) := s.maximal_of_linear d mono h hsize
    (by rw [eq,he])
  have back (hp : ∀ P ∈ s.maximal, SeriesParallel P) (i) : s.f i = B r M.E.ncard i := by
    have hc := s.face_coeff i
    rw [s.exact_of_maximal d mono h hsize hp,he] at hc
    exact_mod_cast hc.symm
  refine ⟨?_,?_,⟨fun hh => hh 1, fun eq => back (fwd eq)⟩,⟨fwd,fun hp => back hp 1⟩⟩
  · intro i
    have hh := ha.coeff_le i
    rw [he,s.face_coeff] at hh
    exact_mod_cast hh
  · rw [deficits_eq,← d.uniform M r hu hr hn]
    exact ha

end Subdivision
end Speyer
