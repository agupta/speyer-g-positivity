import Speyer.Definitions

noncomputable section
namespace Speyer
open Polynomial
abbrev liftPoly (a : ℕ[X]) := a.map (Nat.castRingHom ℤ)
abbrev NN (p : ℤ[X]) := HasNonnegativeQuotient p 1
abbrev factor : ℤ[X] := X * (1 + X)

namespace HasNonnegativeQuotient
variable {p q r : ℤ[X]}
theorem zero (q : ℤ[X]) : HasNonnegativeQuotient 0 q := ⟨0,by simp⟩

theorem add (h : HasNonnegativeQuotient p q) (k : HasNonnegativeQuotient r q) :
    HasNonnegativeQuotient (p+r) q := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := k
  exact ⟨a+b,by rw [Polynomial.map_add,mul_add]⟩

theorem sum {ι : Type*} (s : Finset ι) (f : ι → ℤ[X])
    (h : ∀ i ∈ s, HasNonnegativeQuotient (f i) q) :
    HasNonnegativeQuotient (∑ i ∈ s, f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero q
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem nn (a : ℕ[X]) : NN (liftPoly a) := ⟨a,(one_mul _).symm⟩
theorem mul (h : NN p) (k : HasNonnegativeQuotient r q) : HasNonnegativeQuotient (p * r) q := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := k
  exact ⟨a*b,by rw [Polynomial.map_mul,one_mul,mul_left_comm]⟩

theorem prod {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (h : ∀ i ∈ s, NN (f i)) :
    NN (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self ..)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem coeff_nonneg (h : NN p) (i : ℕ) : 0 ≤ p.coeff i := by
  obtain ⟨a,rfl⟩ := h
  simp [coeff_map]

theorem of_factor (h : HasNonnegativeQuotient p factor) : NN p := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨X*(1+X)*a, by simp [factor]⟩

theorem coeff_le (h : HasNonnegativeQuotient (p - r) factor) (i : ℕ) :
    r.coeff i ≤ p.coeff i := by
  simpa using h.of_factor.coeff_nonneg i

theorem trans_diff (h : HasNonnegativeQuotient (p - q) factor)
    (k : HasNonnegativeQuotient (q - r) factor) : HasNonnegativeQuotient (p - r) factor := by
  rw [← sub_add_sub_cancel p q r]; exact h.add k

end HasNonnegativeQuotient

lemma reverse_jump {p q d : ℤ[X]} {r : ℕ} (h : p.reflect r - q.reflect r = (1 + X) * d)
    (hd : d = 0 ∨ (2 ≤ r ∧ d.natDegree ≤ r - 2 ∧ NN d)) :
    HasNonnegativeQuotient (p - q) factor := by
  rw [← reflect_sub] at h
  have he := congrArg (reflect r) h
  rw [reflect_reflect] at he
  rw [he]
  rcases hd with rfl|⟨hr,hd,a,ha⟩
  · exact ⟨0,by simp [reflect_zero]⟩
  have hx : (1 + X : ℤ[X]).natDegree ≤ 2 :=
    natDegree_add_le_of_degree_le (by simp) (by simp)
  have he' : (1 + X : ℤ[X]).reflect 2 = factor := by
    rw [reflect_add, reflect_one, show (X : ℤ[X]).reflect 2 = X by
      simpa using (reflect_monomial (R := ℤ) 2 1)]
    unfold factor; ring
  refine ⟨a.reflect (r-2), ?_⟩
  have hh := reflect_mul _ _ hx hd
  rw [show 2 + (r-2) = r by omega, he', ha, one_mul,reflect_map] at hh
  rw [ha,one_mul,hh]

end Speyer
