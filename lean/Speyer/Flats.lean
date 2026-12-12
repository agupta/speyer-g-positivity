import Speyer.LocalWeights
import Speyer.Rank

noncomputable section
namespace Speyer
open Matroid Polynomial
open scoped Classical
variable {α : Type} [Finite α]

abbrev Flat (A : Matroid α) := {S : Set α // A.IsFlat S}
abbrev Basis (N : Matroid α) := {I : Set α // N.IsBase I}

scoped instance (priority := high) flatDecEq (A : Matroid α) : DecidableEq (Flat A) :=
  fun _ _ => Classical.propDecidable _
scoped instance flatFinite (A : Matroid α) : Fintype (Flat A) := Fintype.ofFinite _
scoped instance basisFinite (N : Matroid α) : Fintype (Basis N) := Fintype.ofFinite _
scoped instance flatOrder (A : Matroid α) : LocallyFiniteOrder (Flat A) :=
  LocallyFiniteOrder.ofFiniteIcc fun _ _ => Set.toFinite _

def flats (A : Matroid α) : RankedInterval (Flat A) where
  r F := rk A F.val
  n := rank A
  lo := ⟨A.closure ∅,A.isFlat_closure ∅⟩
  hi := ⟨A.E,A.ground_isFlat⟩
  bound F := rk_mono A F.property.subset_ground
  strict := by
    intro S T h
    change rk A S.val < rk A T.val
    by_contra! hn
    have hr : A.eRk T.val ≤ A.eRk S.val := by
      rw [← ENat.coe_toNat (rk_fin A S.val),← ENat.coe_toNat (rk_fin A T.val)]
      exact_mod_cast hn
    have he := (A.isRkFinite_of_finite S.val.toFinite).closure_eq_closure_of_subset_of_eRk_ge_eRk
      (show S.val ⊆ T.val from h.le) hr
    rw [S.property.closure,T.property.closure] at he
    exact h.ne (Subtype.ext he)

/-- Cardinality polarization. -/
def ample (E S : Set α) : ℝ := S.ncard * ((E \ S).ncard : ℝ)

theorem submodular_gap {E S T : Set α} (hs : S ⊆ E) (ht : T ⊆ E) :
    ample E S + ample E T - ample E (S ∪ T) - ample E (S ∩ T) =
      2 * ((S \ T).ncard : ℝ) * ((T \ S).ncard : ℝ) := by
  have aux (A B : Set α) (h : A ⊆ B) :
      ((B \ A).ncard : ℝ) = (B.ncard : ℝ) - A.ncard := by
    rw [eq_sub_iff_add_eq];exact_mod_cast Set.ncard_diff_add_ncard_of_subset h
  have hh : ((S ∪ T).ncard : ℝ) = S.ncard + (T.ncard : ℝ) - (S ∩ T).ncard := by
    rw [eq_sub_iff_add_eq];exact_mod_cast Set.ncard_union_add_ncard_inter S T
  have e₁ : S \ T = S \ (S ∩ T) := by tauto_set
  have e₂ : T \ S = T \ (S ∩ T) := by tauto_set
  unfold ample
  rw [aux _ _ hs,aux _ _ ht,aux _ _ (Set.union_subset hs ht),
    aux _ _ (Set.inter_subset_left.trans hs),e₁,e₂,aux _ _ Set.inter_subset_left,
    aux _ _ Set.inter_subset_right, hh]
  ring

theorem strictly_submodular {E S T : Set α} (hs : S ⊆ E) (ht : T ⊆ E)
    (hu : ¬ S ⊆ T) (hv : ¬ T ⊆ S) :
    ample E (S ∪ T) + ample E (S ∩ T) < ample E S + ample E T := by
  have hu' : 0 < ((S \ T).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos).mpr (Set.diff_nonempty.mpr hu)
  have hv' : 0 < ((T \ S).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos).mpr (Set.diff_nonempty.mpr hv)
  linarith [submodular_gap hs ht,mul_pos hu' hv']

/-- The same polarization on each block of a quotient star. -/
def blockClass (A : Matroid α) (s : Finset (Flat A)) (F : Flat A) : ℝ :=
  let lower := ⋃ G ∈ s, if G < F then G.val else ∅
  let upper := A.E ∩ ⋂ G ∈ s, if F < G then G.val else Set.univ
  ample (upper \ lower) (F.val \ lower)

def ray (S : Set α) : α → ℝ := S.indicator (fun _ => 1)
def score (S : Set α) : (α → ℝ) →ₗ[ℝ] ℝ := ∑ e ∈ S.toFinite.toFinset, LinearMap.proj e

lemma score_ground {N : Matroid α} (I : Basis N) :
    score I.val (ray N.E) = (rank N : ℝ) := by
  have hr : rank N = I.val.ncard := rk_basis (isBasis_ground_iff.mpr I.property)
  rw [hr,Set.ncard_eq_toFinset_card I.val,score,LinearMap.sum_apply]
  calc
    _ = ∑ _ ∈ I.val.toFinite.toFinset, (1:ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Set.indicator_of_mem (I.property.subset_ground (I.val.toFinite.mem_toFinset.mp hi)) (fun _ => (1:ℝ))
    _ = _ := by simp

/-- At the vertex complementary to B, minimizing is equivalent to
maximizing the score of B. The redundant comparison with itself is 1. -/
def slope (A N : Matroid α) (B J : Basis N) (F : Flat A) : ℝ :=
  (score B.val - score J.val) (ray F.val)

def Pointed (A N : Matroid α) (B : Basis N) :=
  ∀ s ∈ (flats A).fan, ∀ i ∈ s, ∃ d : Basis N → ℝ, ∀ k ∈ s,
    ∑ j, d j * slope A N B j k = if k = i then 1 else 0

def vertex (A N : Matroid α) (B : Basis N) (w : α → ℝ) (hp : Pointed A N B) :
    Chart (Flat A) (Basis N) where
  fan := (flats A).fan
  down := (flats A).down
  offset J := if J = B then 1 else (score J.val - score B.val) w
  slope := slope A N B
  separate := hp

lemma vertex_form {A N : Matroid α} (he : A.E = N.E) {B : Basis N} (hp : Pointed A N B)
    (w : α → ℝ) (v : Basis N → ℝ) :
    ∃ ℓ : (α → ℝ) →ₗ[ℝ] ℝ, ℓ (ray A.E) = 0 ∧
      ∀ i, (vertex A N B w hp).form v i = ℓ (ray i.val) := by
  refine ⟨∑ J, v J • (score B.val - score J.val),?_,?_⟩
  · rw [he,LinearMap.sum_apply]
    simp [score_ground]
  · intro i
    simp [vertex,Chart.form,slope,LinearMap.sum_apply]

end Speyer
