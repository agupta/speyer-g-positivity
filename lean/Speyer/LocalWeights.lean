import Speyer.Paths
import Speyer.Chamber

/-! The characteristic weight of a flag is the product over consecutive
strict intervals, evaluated in the basis t^k (1+t)^(h-k). -/
noncomputable section
namespace Speyer
open Polynomial Finset Incidence IncidenceAlgebra
open scoped Classical

def homogenize (h : ℕ) (p : ℤ[X]) : ℤ[X] :=
  ∑ k ∈ range (h+1), C (p.coeff k) * brick h k

lemma homogenize_sum {ι : Type} (s : Finset ι) (f : ι → ℤ[X]) (h : ℕ) :
    homogenize h (∑ i ∈ s, f i) = ∑ i ∈ s, homogenize h (f i) := by
  simp only [homogenize,finset_sum_coeff,map_sum,sum_mul]
  rw [sum_comm]

lemma homogenize_shift (h d : ℕ) (p : ℤ[X]) (hd : d ≤ h) :
    homogenize h ((-X)^d * p) = (-X)^d * homogenize (h-d) p := by
  unfold homogenize
  rw [show h + 1 = d + (h-d+1) by omega,sum_range_add, sum_eq_zero
    (s := range d) (fun i hi => by
      rw [neg_pow,← C_1,← C_neg,← map_pow,mul_assoc,coeff_C_mul,coeff_X_pow_mul',
        if_neg (not_le_of_gt (mem_range.mp hi)),mul_zero,map_zero,zero_mul]),
    zero_add,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [neg_pow,← C_1,← C_neg,← map_pow,mul_assoc,coeff_C_mul,coeff_X_pow_mul',
    if_pos (Nat.le_add_right ..),Nat.add_sub_cancel_left,map_mul]
  unfold brick
  rw [pow_add,← Nat.sub_sub]; ring

/-- Finite ranked interval, with endpoints explicit. -/
structure RankedInterval (F : Type) [PartialOrder F] where
  r : F → ℕ
  strict : StrictMono r
  n : ℕ
  bound : ∀ a, r a ≤ n
  lo : F
  hi : F

namespace RankedInterval
variable {F : Type} [PartialOrder F] [Fintype F] (I : RankedInterval F)

def fan := univ.filter (Paths.Chain I.lo I.hi)

lemma mem_fan {s} : s ∈ I.fan ↔ Paths.Chain I.lo I.hi s := by simp [fan]

lemma down : Downward I.fan := by
  intro s hs t ht
  obtain ⟨hl,hh⟩ := I.mem_fan.mp hs
  exact I.mem_fan.mpr ⟨fun i hi => hl i (ht hi),fun i hi j hj => hh i (ht hi) j (ht hj)⟩

lemma size (s) (hs : s ∈ I.fan) : s.card ≤ I.n - 1 := by
  obtain ⟨hl,hh⟩ := I.mem_fan.mp hs
  rw [← card_range (I.n - 1)]
  apply card_le_card_of_injOn (fun i => I.r i - 1)
  · intro i hi
    have := I.strict (hl _ hi).1
    have := I.strict (hl _ hi).2
    have := I.bound I.hi
    exact mem_range.mpr (by dsimp only;omega)
  · intro i hi j hj he
    have := I.strict (hl _ hi).1
    have := I.strict (hl _ hj).1
    change I.r i - 1 = I.r j - 1 at he
    rcases hh i hi j hj with h|h
    · exact h.eq_or_lt.resolve_right fun hl => by have := I.strict hl; omega
    · exact (h.eq_or_lt.resolve_right fun hl => by have := I.strict hl; omega).symm

lemma link_size {s} (t) (ht : t ∈ starFan I.fan s) : t.card ≤ I.n - 1 - s.card := by
  obtain ⟨hd,h⟩ := mem_star.mp ht
  have hh := I.size _ h
  rw [card_union_of_disjoint hd] at hh
  omega

variable [DecidableLE F] [LocallyFiniteOrder F]
abbrev A (F : Type) [PartialOrder F] := IncidenceAlgebra ℤ[X] F

def H : A F := hilbert I.r I.n (-X) - 1
def Y : A F := I.H * series I.n ((-X : ℤ[X]) • I.H)

omit [Fintype F] in
lemma h_diag (i : F) : I.H i i = 0 := by
  have hh := congrArg (fun T : A F => T i i)
    (hilbert_recurrence I.r I.strict I.bound (-X : ℤ[X]))
  simp [jump_diag] at hh
  simp [H, sub_apply,hh]

omit [Fintype F] in
lemma strictH : Paths.Strict I.H := by
  intro a b h
  exact (le_of_ne_zero h).lt_of_ne (by rintro rfl; exact h (I.h_diag a))

omit [Fintype F] in
/-- The factor 1-s clears the reduced characteristic polynomial.
This identifies Y by Möbius inversion without any Hilbert-space input. -/
theorem moebius {a b : F} (hab : a < b) :
    (1-X) * I.Y a b = ∑ i ∈ Icc a b, X ^ (I.r i - I.r a) * mu ℤ[X] a i := by
  simpa only [Y,H,sub_eq_add_neg, neg_neg] using characteristic I.r I.strict I.bound
    (-X : ℤ[X]) (hilbert_recurrence I.r I.strict I.bound _) hab

lemma y_rec (a b : F) : I.Y a b = I.H a b + -X * ∑ i, I.H a i * I.Y i b := by
  have he : (1 - (-X : ℤ[X]) • I.H) * series I.n ((-X : ℤ[X]) • I.H) = 1 :=
    resolvent I.r I.strict I.bound (fun i => by simp [I.h_diag])
  rw [sub_mul,one_mul,smul_mul_assoc,sub_eq_iff_eq_add] at he
  have hs : ∀ (T : A F), I.H * ((-X : ℤ[X]) • T) = (-X : ℤ[X]) • (I.H * T) := by
    intro T; apply IncidenceAlgebra.ext; intro i j _
    simp only [mul_apply,constSMul_apply,smul_eq_mul,mul_sum]
    apply sum_congr rfl; intros;ring
  have hh : I.Y = I.H + (-X : ℤ[X]) • (I.H * I.Y) := by
    change series _ _ = 1 + (-X : ℤ[X]) • I.Y at he
    exact (congrArg (fun T => I.H * T) he).trans (by rw [mul_add,mul_one,hs])
  have ht := congrArg (fun T : A F => T a b) hh
  simp only [add_apply,constSMul_apply,smul_eq_mul,mul_apply] at ht
  rw [ht]
  congr 2
  apply sum_subset (subset_univ _)
  intro i _ hi
  by_contra hn
  exact hi (mem_Icc.mpr ⟨le_of_ne_zero (left_ne_zero_of_mul hn),
    le_of_ne_zero (right_ne_zero_of_mul hn)⟩)

def hilb (s : Finset F) := Paths.path I.H I.lo I.hi s
def Q (s : Finset F) := homogenize (I.n-1-s.card) (Paths.path I.Y I.lo I.hi s)

lemma refined (s : Finset F) :
    Paths.path I.Y I.lo I.hi s = refineSum I.fan I.hilb (-X) s := by
  rw [← Paths.path_refinements I.strictH (-X) I.y_rec]
  symm
  apply sum_subset (subset_univ _)
  intro t _ ht
  have hz : I.hilb t = 0 := by
    by_contra hn
    exact ht (I.mem_fan.mpr (Paths.support I.strictH hn).2)
  simp [hz]


lemma link_refined {s t : Finset F} (ht : t ∈ starFan I.fan s) :
    Paths.path I.Y I.lo I.hi (s ∪ t) =
      refineSum (starFan I.fan s) (fun u => I.hilb (s ∪ u)) (-X) t := by
  rw [I.refined,refineSum,refineSum,← sum_filter,← sum_filter]
  symm
  apply sum_bij (fun u _ => s ∪ u)
  · intro u hu
    obtain ⟨hu,hh⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨(mem_star.mp hu).2,union_subset_union Subset.rfl hh⟩
  · intro u hu v hv he
    have hh := congrArg (fun w => w \ s) he
    simpa only [union_sdiff_cancel_left (mem_star.mp (mem_filter.mp hu).1).1,
      union_sdiff_cancel_left (mem_star.mp (mem_filter.mp hv).1).1] using hh
  · intro v hv
    obtain ⟨hv,he⟩ := mem_filter.mp hv
    have hs := subset_union_left.trans he
    refine ⟨v \ s,mem_filter.mpr ⟨mem_star.mpr ⟨disjoint_left.mpr
      (fun _ ha hb => (mem_sdiff.mp hb).2 ha),by rwa [union_sdiff_of_subset hs]⟩,?_⟩,
      union_sdiff_of_subset hs⟩
    exact fun i hi => mem_sdiff.mpr ⟨he (mem_union_right _ hi),
      disjoint_left.mp (mem_star.mp ht).1.symm hi⟩
  · intro u hu
    have hd := (mem_star.mp (mem_filter.mp hu).1).1
    have hh : (s ∪ u) \ (s ∪ t) = u \ t := by
      ext i
      by_cases hi : i ∈ s
      · simp [hi,disjoint_left.mp hd hi]
      · simp [hi]
    rw [hh]

theorem weight_change {s : Finset F} (m : Finset F → ℕ → ℕ)
    (fy : ∀ u ∈ starFan I.fan s, ∀ k, (I.hilb (s ∪ u)).coeff k = (m u k : ℤ))
    {t} (ht : t ∈ starFan I.fan s) :
    I.Q (s ∪ t) = refineSum (starFan I.fan s) (starPoly (I.n-1-s.card) m) (-X) t := by
  rw [Q,I.link_refined ht,refineSum,refineSum,← sum_filter,← sum_filter,homogenize_sum]
  apply sum_congr rfl
  intro u hu
  obtain ⟨hu,hsub⟩ := mem_filter.mp hu
  have h₁ := card_le_card hsub
  have h₂ := I.link_size u hu
  rw [card_union_of_disjoint (mem_star.mp ht).1,card_sdiff_of_subset hsub,
    homogenize_shift _ _ _ (by omega),
    show I.n-1-(s.card+t.card)-(u.card-t.card) = I.n-1-s.card-u.card by omega]
  simp only [homogenize,starPoly,fy u hu,C_eq_natCast]

end RankedInterval
end Speyer
