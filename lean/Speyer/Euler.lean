import Speyer.Concentration
import Speyer.FlagSum

noncomputable section
namespace Speyer
open Module Polynomial Finset
open scoped Classical

def brick {R : Type} [CommSemiring R] (h p : ℕ) : R[X] := X ^ p * (1 + X) ^ (h-p)

def euler (h : ℕ) (D : ℕ → ℕ → ℕ) : ℤ[X] :=
  ∑ p ∈ range (h+1), (∑ q ∈ range (h+1), (-1 : ℤ[X]) ^ (h+p+q) * (D p q : ℤ[X])) *
    brick h p

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {H H' : Lefschetz V} {T : Operators H} {U : Operators H'} {h : ℕ}
    (G : Bigrading H T h) (J : Bigrading H' U h)

lemma sign_even (n : ℕ) : (-1 : ℤ[X])^(n+n) = 1 := by
  rw [pow_add,← mul_pow,neg_one_mul,neg_neg,one_pow]

lemma Bigrading.euler_column (rev : G.Reversed J) (p : ℕ) (hp : p ≤ h) :
    (∑ q ∈ range (h+1), (-1 : ℤ[X]) ^ (h+p+q) * (finrank ℝ (G.K p q) : ℤ[X])) =
      (G.betti p (h-p : ℕ) : ℤ[X]) := by
  let f (q : ℕ) := (-1 : ℤ[X]) ^ (h+p+q) * (G.incoming p q : ℤ[X])
  have eq (q : ℕ) : (-1 : ℤ[X]) ^ (h+p+q) * (finrank ℝ (G.K p q) : ℤ[X]) =
      (f q - f (q+1)) + (if h-p = q then (G.betti p q : ℤ[X]) else 0) := by
    rw [G.dimension]
    unfold f
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_succ,← add_assoc, pow_succ]
    by_cases hq : h-p = q
    · rw [if_pos hq,show h+p+q = h+h by omega,sign_even];ring
    · rw [if_neg hq,G.concentration J rev (by omega : (p : ℤ)+q ≠ h),Nat.cast_zero]
      ring
  simp_rw [eq]
  rw [sum_add_distrib,sum_range_sub',sum_ite_eq,if_pos (mem_range.mpr (by omega))]
  simp [f,G.bottom,G.top]

def multiplicities (p : ℕ) := G.betti p (h-p : ℕ)

theorem Bigrading.euler_eq (rev : G.Reversed J) :
    euler h (fun p q => finrank ℝ (G.K p q)) =
    ∑ p ∈ range (h+1), (multiplicities G p : ℤ[X]) * brick h p := by
  apply sum_congr rfl
  intro p hp
  rw [G.euler_column J rev p (mem_range_succ_iff.mp hp)]
  rfl

lemma bricks_nn (h : ℕ) (b : ℕ → ℕ) :
    NN (∑ p ∈ range (h+1), (b p : ℤ[X]) * brick h p) := by
  refine ⟨∑ p ∈ range (h+1), (b p : ℕ[X]) * brick h p,?_⟩
  simp [Polynomial.map_sum,brick]

variable {ι : Type} [DecidableEq ι] (F : Finset (Finset ι)) (m : Finset ι → ℕ → ℕ)
    (pos : ι → Prop)

def starPoly (h : ℕ) (m : Finset ι → ℕ → ℕ) (σ : Finset ι) : ℤ[X] :=
  ∑ k ∈ range (h - σ.card+1), (m σ k : ℤ[X]) * brick (h-σ.card) k

def gradedDim (h : ℕ) (p q : ℕ) :=
  ∑ σ ∈ F, ∑ k ∈ range (h-σ.card+1),
    if k + negCount pos σ = p then (if k + posCount pos σ = q then m σ k else 0) else 0

omit [DecidableEq ι] in
lemma graded_euler (hb : ∀ σ ∈ F, σ.card ≤ h) :
    euler h (gradedDim F m pos h) =
    ∑ σ ∈ F, (-1 : ℤ[X]) ^ (h+σ.card) * X ^ negCount pos σ *
        (1+X) ^ posCount pos σ * starPoly h m σ := by
  unfold euler gradedDim starPoly
  simp only [Nat.cast_sum,mul_sum]
  conv_lhs =>
    arg 2; ext p
    rw [sum_comm]
    simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ hs
  have hh := hb σ hs
  have hc := sign_count pos σ
  conv_lhs =>
    arg 2; ext p
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  have := mem_range.mp hk
  rw [sum_eq_single (k+negCount pos σ)]
  · rw [sum_eq_single (k+posCount pos σ)]
    · rw [if_pos rfl,if_pos rfl,
        show h + (k+negCount pos σ) + (k+posCount pos σ) = h + σ.card + (k+k) by omega,
        pow_add,sign_even,mul_one]
      unfold brick
      rw [show h - (k+negCount pos σ) = posCount pos σ + (h-σ.card-k) by omega,
        pow_add,pow_add]
      ring
    · intro q _ hq; simp [Ne.symm hq]
    · intro hq; exact (hq (mem_range.mpr (by omega))).elim
  · intro p _ hp; simp [Ne.symm hp]
  · intro hp; exact (hp (mem_range.mpr (by omega))).elim

theorem local_expansion (hd : Downward F) (hb : ∀ σ ∈ F, σ.card ≤ h)
    (hm : ∀ p q : ℕ, finrank ℝ (G.K p q) = gradedDim F m pos h p q) (rev : G.Reversed J) :
    localIndex F (refineSum F (starPoly h m) (-X)) h pos =
      ∑ p ∈ range (h+1), (multiplicities G p : ℤ[X]) * brick h p := by
  rw [signed_polynomial hd,← graded_euler F m pos hb,← G.euler_eq J rev]
  simp_rw [hm]

end Speyer
