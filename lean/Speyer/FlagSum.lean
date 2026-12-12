import Speyer.Incidence
import Speyer.Polynomial

noncomputable section
namespace Speyer
open Polynomial Finset
open scoped Classical
variable {ι : Type*} [DecidableEq ι] {R : Type*} [CommRing R]

def Downward (F : Finset (Finset ι)) := ∀ σ ∈ F, ∀ τ ⊆ σ, τ ∈ F

def refineSum (F : Finset (Finset ι)) (H : Finset ι → R) (u : R) (τ : Finset ι) :=
  ∑ σ ∈ F, if τ ⊆ σ then u ^ (σ \ τ).card * H σ else 0

def posCount (p : ι → Prop) (σ : Finset ι) := (σ.filter p).card
def negCount (p : ι → Prop) (σ : Finset ι) := (σ.filter fun i => ¬ p i).card

omit [DecidableEq ι] in
lemma sign_count (p : ι → Prop) (σ : Finset ι) :
    posCount p σ + negCount p σ = σ.card := card_filter_add_card_filter_not p

lemma sign_product (p : ι → Prop) (σ : Finset ι) (w u : R) :
    (∑ τ ∈ σ.powerset, (if ∀ i ∈ τ, p i then w ^ τ.card else 0) * u ^ (σ \ τ).card) =
      (w + u) ^ posCount p σ * u ^ negCount p σ := by
  have he := prod_add (fun i => if p i then w else 0) (fun _ => u) σ
  simp only [prod_ite_zero,prod_const] at he
  rw [← he]
  simp only [ite_add,zero_add,prod_ite (p := p),prod_const,posCount,negCount]

/-- Boolean summation over all positive faces of each fixed refinement. -/
theorem signed_refinement {F : Finset (Finset ι)} (hF : Downward F)
    (H : Finset ι → R) (p : ι → Prop) (w u : R) :
    (∑ τ ∈ F, (if ∀ i ∈ τ, p i then w ^ τ.card else 0) * refineSum F H u τ) =
      ∑ σ ∈ F, (w+u) ^ posCount p σ * u ^ negCount p σ * H σ := by
  simp only [refineSum,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ hσ
  rw [← sign_product, sum_mul]
  have hs : σ.powerset ⊆ F := fun _ h => hF σ hσ _ (mem_powerset.mp h)
  rw [← sum_subset hs (fun τ _ ht => by rw [if_neg (mt mem_powerset.mpr ht),mul_zero])]
  exact sum_congr rfl fun τ hτ => by rw [if_pos (mem_powerset.mp hτ),mul_assoc]

theorem signed_normalized {F : Finset (Finset ι)} (hF : Downward F)
    (H : Finset ι → R) (p : ι → Prop) (s : R) :
    (∑ τ ∈ F, (if ∀ i ∈ τ, p i then (s-1) ^ τ.card else 0) * refineSum F H (-s) τ) =
      ∑ σ ∈ F, (-1 : R) ^ σ.card * s ^ negCount p σ * H σ := by
  rw [signed_refinement hF]
  refine sum_congr rfl fun σ _ => ?_
  rw [show s-1 + -s = -1 by ring, ← sign_count p σ,pow_add,neg_eq_neg_one_mul s,mul_pow]
  ring

def localIndex (F : Finset (Finset ι)) (Q : Finset ι → ℤ[X]) (h : ℕ) (p : ι → Prop) :=
  ∑ τ ∈ F, if ∀ i ∈ τ, p i then (-1 : ℤ[X]) ^ (h+τ.card) * Q τ else 0

/-- Homogenization with s=t/(1+t), without rational functions. -/
theorem signed_polynomial {F : Finset (Finset ι)} (hF : Downward F)
    (P : Finset ι → ℤ[X]) (h : ℕ) (p : ι → Prop) :
    localIndex F (refineSum F P (-X)) h p =
      ∑ σ ∈ F, (-1 : ℤ[X]) ^ (h+σ.card) * X ^ negCount p σ *
        (1+X) ^ posCount p σ * P σ := by
  have he := congrArg (fun y : ℤ[X] => (-1)^h * y) (signed_refinement hF P p (-1) (-X))
  dsimp only at he
  rw [mul_sum,mul_sum] at he
  refine Eq.trans (sum_congr rfl fun τ _ => ?_) (he.trans (sum_congr rfl fun σ _ => ?_))
  · simp only [pow_add]; split <;> simp [mul_assoc]
  · rw [show (-1 : ℤ[X]) + -X = -(1+X) by ring,neg_pow (1+X : ℤ[X]),neg_pow (X : ℤ[X]), ← sign_count p σ,pow_add,pow_add]
    ring
end Speyer
