import Speyer.SignedComplex

noncomputable section
namespace Speyer
open Module
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The depth n is h-p-q. The two projections read the first two
coefficients of the Lefschetz string decomposition. The degree form
includes the signed primitive weight at the degree of the first input. -/
structure Lefschetz (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  D : ℤ → Submodule ℝ V
  P : ℕ → Submodule ℝ V
  L : End ℝ V
  first : End ℝ V
  second : End ℝ V
  degree : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  primitive : ∀ n, P n ≤ D n
  top : ∀ n, ∀ x ∈ P n, (L^(n+1)) x = 0
  injective : ∀ n : ℕ, ∀ x ∈ D (n+1), L x = 0 → x = 0
  decompose : ∀ n : ℕ, ∀ x ∈ D n, ∃ u ∈ P n, ∃ y ∈ D (n+2), x = u + L y
  first_P : ∀ n, ∀ x ∈ P n, first x = x
  first_L : ∀ x, first (L x) = 0
  second_L : ∀ n : ℕ, ∀ x ∈ D (n+1), second (L x) = first x
  split : ∀ n : ℕ, ∀ x ∈ D (n-1), (L^(n+1)) x = 0 →
    x = first x + L (second x) ∧ second x ∈ P (n+1) ∧
    (n = 0 → first x = 0) ∧ (∀ k, n = k+1 → first x ∈ P k)
  skew : ∀ x y, degree (L x) y = -degree x (L y)
  hr : ∀ n, ∀ x ∈ P n, ∀ y ∈ P n, degree x ((L^n) y) = inner ℝ x y

structure Operators (H : Lefschetz V) where
  d : End ℝ V
  δ : End ℝ V
  up : ∀ n, ∀ x ∈ H.D n, d x ∈ H.D (n-1)
  across : ∀ n, ∀ x ∈ H.D n, δ x ∈ H.D (n-1)
  dd : d * d = 0
  δδ : δ * δ = 0
  homotopy : d * δ + δ * d = H.L
  transpose : ∀ x y, H.degree (d x) y = H.degree x (δ y)

namespace Operators
variable {H : Lefschetz V} (T : Operators H)

def a := H.first * T.d
def b := H.second * T.d
def c := H.first * T.δ
def e := H.second * T.δ

lemma dL : Commute T.d H.L := by
  unfold Commute SemiconjBy
  rw [← T.homotopy,mul_add,add_mul,← mul_assoc, T.dd, zero_mul,
    mul_assoc T.δ,T.dd,mul_zero,zero_add,add_zero,mul_assoc]

lemma δL : Commute T.δ H.L := by
  unfold Commute SemiconjBy
  rw [← T.homotopy,mul_add,add_mul,mul_assoc T.d,T.δδ,mul_zero,
    ← mul_assoc T.δ T.δ,T.δδ,zero_mul,zero_add,add_zero,mul_assoc]

lemma dL_apply (x : V) : T.d (H.L x) = H.L (T.d x) :=
  DFunLike.congr_fun T.dL.eq x
lemma δL_apply (x : V) : T.δ (H.L x) = H.L (T.δ x) :=
  DFunLike.congr_fun T.δL.eq x
lemma dd_apply (x : V) : T.d (T.d x) = 0 := DFunLike.congr_fun T.dd x
lemma homotopy_apply (x : V) : T.d (T.δ x) + T.δ (T.d x) = H.L x :=
  DFunLike.congr_fun T.homotopy x

variable {n : ℕ} {x y : V}

lemma cut_d (hx : x ∈ H.P n) : T.d x = T.a x + H.L (T.b x) ∧ T.b x ∈ H.P (n+1) ∧
    (n = 0 → T.a x = 0) ∧ (∀ k, n = k+1 → T.a x ∈ H.P k) := by
  apply H.split n _ (T.up _ _ (H.primitive _ hx))
  rw [← End.mul_apply,(T.dL.pow_right _).symm.eq,End.mul_apply,H.top _ _ hx,map_zero]

lemma cut_δ (hx : x ∈ H.P n) : T.δ x = T.c x + H.L (T.e x) ∧ T.e x ∈ H.P (n+1) ∧
    (n = 0 → T.c x = 0) ∧ (∀ k, n = k+1 → T.c x ∈ H.P k) := by
  apply H.split n _ (T.across _ _ (H.primitive _ hx))
  rw [← End.mul_apply,(T.δL.pow_right _).symm.eq,End.mul_apply,H.top _ _ hx,map_zero]

lemma a_square (hx : x ∈ H.P n) : T.a (T.a x) = 0 := by
  have hh := congrArg H.first (T.dd_apply x)
  rw [(T.cut_d hx).1] at hh
  rw [map_add,T.dL_apply,map_add,H.first_L,add_zero,map_zero] at hh
  exact hh

lemma shift_zero (u v : V) (m : ℕ) (h : (H.L ^ m) u = 0) :
    H.degree u ((H.L ^ m) v) = 0 := by
  induction m generalizing u with
  | zero => simp only [pow_zero, End.one_apply] at h; rw [h,map_zero]; rfl
  | succ m ih =>
    rw [pow_succ,End.mul_apply] at h
    rw [pow_succ',End.mul_apply, ← neg_eq_zero,← H.skew]
    exact ih _ h

/-- Transpose across the first primitive projection. -/
lemma adjoint_a (hx : x ∈ H.P (n+1)) (hy : y ∈ H.P n) :
    inner ℝ (T.a x) y = inner ℝ x (T.e y) := by
  have dx := T.cut_d hx
  have dy := T.cut_δ hy
  have hh := T.transpose x ((H.L ^ n) y)
  have hc : (H.L ^ n) (T.c y) = 0 := by
    cases n with
    | zero => rw [dy.2.2.1 rfl,map_zero]
    | succ k => exact H.top _ _ (dy.2.2.2 k rfl)
  have he : T.δ ((H.L^n) y) = (H.L^n) (T.δ y) :=
    DFunLike.congr_fun (T.δL.pow_right n).eq y
  rw [dx.1,map_add,LinearMap.add_apply,H.skew,← End.mul_apply,← pow_succ',
    H.top _ _ hy,map_zero,neg_zero,add_zero,he,dy.1,map_add,hc,zero_add,
    ← End.mul_apply,← pow_succ,H.hr _ _ (dx.2.2.2 n rfl) _ hy,H.hr _ _ hx _ dy.2.1] at hh
  exact hh

lemma adjoint_b (hx : x ∈ H.P n) (hy : y ∈ H.P (n+1)) :
    inner ℝ (T.b x) y = -inner ℝ x (T.c y) := by
  have dx := T.cut_d hx
  have dy := T.cut_δ hy
  have ha : (H.L ^ n) (T.a x) = 0 := by
    cases n with
    | zero => rw [dx.2.2.1 rfl,map_zero]
    | succ k => exact H.top _ _ (dx.2.2.2 k rfl)
  have hh := T.transpose x ((H.L^n) y)
  have he : T.δ ((H.L^n) y) = (H.L^n) (T.δ y) :=
    DFunLike.congr_fun (T.δL.pow_right n).eq y
  rw [dx.1,map_add,LinearMap.add_apply,shift_zero _ _ _ ha,zero_add,H.skew,
    ← End.mul_apply,← pow_succ',he,dy.1,map_add,← End.mul_apply (H.L^n) H.L,← pow_succ,
    map_add,shift_zero _ _ _ (H.top _ _ hx),add_zero,
    H.hr _ _ dx.2.1 _ hy,H.hr _ _ hx _ (dy.2.2.2 n rfl)] at hh
  exact neg_eq_iff_eq_neg.mp hh

end Operators
end Speyer
