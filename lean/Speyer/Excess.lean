import Speyer.TheoremAC

noncomputable section
namespace Speyer
open Polynomial Matroid
open scoped Classical
variable {α : Type} [Finite α] {g : Matroid α → ℤ[X]} {M : Matroid α}

lemma natPoly_add_eq_zero {a b : ℕ[X]} : a + b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hh (i : ℕ) := congrArg (fun p : ℕ[X] => p.coeff i) h
    simp only [coeff_add,coeff_zero,Nat.add_eq_zero_iff] at hh
    exact ⟨Polynomial.ext fun i => (hh i).1, Polynomial.ext fun i => (hh i).2⟩
  · rintro ⟨rfl,rfl⟩; simp

lemma excess_product {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (P : ι → Prop)
    (h : ∀ i ∈ s, ∃ a : ℕ[X], f i = X + factor * liftPoly a ∧ (a = 0 ↔ P i)) :
    ∃ a : ℕ[X], (∏ i ∈ s, f i) = X ^ s.card + X ^ s.card * (1 + X) * liftPoly a ∧
      (a = 0 ↔ ∀ i ∈ s, P i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp [liftPoly]⟩
  | @insert i s hi ih =>
    obtain ⟨a,ha,ha'⟩ := h i (Finset.mem_insert_self ..)
    obtain ⟨b,hb,hb'⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨a+b+(1+X)*a*b,?_,?_⟩
    · rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ, ha, hb]
      simp only [liftPoly, factor, Polynomial.map_add,Polynomial.map_mul,
        Polynomial.map_one,Polynomial.map_X]
      ring
    · rw [natPoly_add_eq_zero,natPoly_add_eq_zero,Finset.forall_mem_insert,← ha',← hb']
      exact ⟨And.left,fun hab => ⟨hab,by rw [hab.1,mul_zero,zero_mul]⟩⟩

/-- Component excess and its complete vanishing criterion, including the empty product. -/
theorem component_excess (s : PolynomialLaws g) (mono : MinorMonotone g) (h : Clean M) :
    ∃ a : ℕ[X], g M = X ^ c M + X ^ c M * (1 + X) * liftPoly a ∧
      (a = 0 ↔ ∀ S ∈ components M, SeriesParallel (M ↾ S)) := by
  rw [s.product _ h]
  apply excess_product
  intro S hs
  have hc := (mem_components.mp hs).2.1
  have hn := component_size h hs
  obtain ⟨a,ha⟩ := connected_excess s mono hc hn
  refine ⟨a,by rw [← sub_add_cancel (g (M ↾ S)) X, ha,add_comm],?_⟩
  constructor
  · rintro rfl
    apply s.classify _ hc hn
    have hh : g (M ↾ S) = X := sub_eq_zero.mp (by simpa using ha)
    simp [hh]
  · intro hp
    rw [s.seriesParallel _ hp, sub_self] at ha
    have hf : factor ≠ 0 := mul_ne_zero X_ne_zero (fun he => by
      have := congrArg (fun p : ℤ[X] => p.coeff 0) he
      simp at this)
    have hz := (mul_eq_zero.mp ha.symm).resolve_left hf
    apply Polynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective
    simpa using hz

lemma cell_excess (s : PolynomialLaws g) (mono : MinorMonotone g) (h : Clean M)
    (hn : M.E.Nonempty) : HasNonnegativeQuotient (g M - X ^ c M) factor := by
  obtain ⟨a,ha,_⟩ := component_excess s mono h
  refine ⟨X ^ (c M - 1) * a, ?_⟩
  rw [ha,add_sub_cancel_left,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
  have hx : (X : ℤ[X]) ^ c M = X * X ^ (c M - 1) := by
    rw [← pow_succ',Nat.sub_add_cancel (count_pos hn)]
  rw [hx]; unfold factor liftPoly; ring

end Speyer
