import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! Block operators on a tagged direct sum. The two directions at a ray
are restriction and Gysin, interchanged for a negative ray. -/
noncomputable section
namespace Speyer
open Module Finset
open scoped Classical
variable {ι V : Type} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def toggle (j : ι) (s : Finset ι) := if j ∈ s then s.erase j else insert j s

def incidenceSign (o : ι → ℕ) (i : ι) (s : Finset ι) : ℝ :=
  (-1) ^ (s.filter fun j => o j < o i).card

omit [Fintype ι] in
lemma sign_toggle (o : ι → ℕ) (i j : ι) (s : Finset ι) :
    incidenceSign o i (toggle j s) =
      (if o j < o i then -1 else 1) * incidenceSign o i s := by
  have aux (t : Finset ι) (ht : j ∉ t) :
      incidenceSign o i (insert j t) =
        (if o j < o i then -1 else 1) * incidenceSign o i t := by
    unfold incidenceSign
    by_cases h : o j < o i
    · simp [filter_insert,h,ht,pow_succ']
    · simp [filter_insert,h]
  unfold toggle
  split
  next h =>
    have hh := aux (s.erase j) (notMem_erase _ _)
    rw [insert_erase h] at hh
    rw [hh]; split <;> simp
  next h => exact aux _ h

/-- Linear data for the stars. A zero block is allowed, so a missing
common coface has zero mixed composition in the square law. -/
structure StarMaps (ι V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  piece : Finset ι → Submodule ℝ V
  total : ∀ f g : End ℝ V, (∀ s, ∀ x ∈ piece s, f x = g x) → f = g
  order : ι → ℕ
  inj : Function.Injective order
  parity : ι → End ℝ V
  parity_on : ∀ i s, ∀ x ∈ piece s, parity i x = incidenceSign order i s • x
  move : Bool → ι → End ℝ V
  target : ∀ b i s, ∀ x ∈ piece s, move b i x ∈ piece (toggle i s)
  square : ∀ b c i j, i ≠ j → move b i * move c j = move c j * move b i
  rayClass : ι → End ℝ V
  /-- GR on a summand missing the ray and RG on a summand containing it.
  Only one composition can act on any given source. -/
  gysin : ∀ i, move false i * move true i + move true i * move false i = rayClass i

namespace StarMaps
variable (A : StarMaps ι V)
def arrow (b : Bool) (i : ι) := A.move b i * A.parity i

omit [Fintype ι] in
lemma arrow_comp (b c : Bool) (i j : ι) (s : Finset ι) {x : V} (hx : x ∈ A.piece s) :
    (A.arrow b i * A.arrow c j) x =
      (incidenceSign A.order j s * incidenceSign A.order i (toggle j s)) •
      (A.move b i * A.move c j) x := by
  simp only [arrow,End.mul_apply,A.parity_on j s x hx,map_smul,
    A.parity_on i _ _ (A.target c j s x hx),mul_smul]

omit [Fintype ι] in
lemma same (b c : Bool) (i : ι) :
    A.arrow b i * A.arrow c i = A.move b i * A.move c i := by
  apply A.total
  intro s x hx
  rw [A.arrow_comp b c i i s hx,sign_toggle,if_neg (lt_irrefl _),one_mul,
    incidenceSign,← mul_pow,neg_one_mul,neg_neg,one_pow,one_smul]

omit [Fintype ι] in
lemma cross (b c : Bool) {i j : ι} (h : i ≠ j) :
    A.arrow b i * A.arrow c j + A.arrow c j * A.arrow b i = 0 := by
  apply A.total
  intro s x hx
  rw [LinearMap.add_apply,A.arrow_comp b c i j s hx,A.arrow_comp c b j i s hx,
    sign_toggle,sign_toggle,A.square b c i j h,← add_smul,LinearMap.zero_apply]
  have he : A.order i ≠ A.order j := A.inj.ne h
  rcases he.lt_or_gt with hl|hl
  · rw [if_neg hl.not_gt,if_pos hl,show ∀ a b : ℝ, a * (1 * b) + b * (-1 * a) = 0 by
      intros; ring,zero_smul]
  · rw [if_pos hl,if_neg hl.not_gt,show ∀ a b : ℝ, a * (-1 * b) + b * (1 * a) = 0 by
      intros; ring,zero_smul]

def diff (b : Bool) (w : ι → ℝ) : End ℝ V := ∑ i, w i • A.arrow b i

def d := A.diff false (fun _ => 1)
def delta (w : ι → ℝ) := A.diff true w
def classOp (w : ι → ℝ) := ∑ i, w i • A.rayClass i

lemma anti (b c : Bool) (v w : ι → ℝ) :
    A.diff b v * A.diff c w + A.diff c w * A.diff b v =
      ∑ i, (v i * w i) • (A.move b i * A.move c i + A.move c i * A.move b i) := by
  unfold diff
  rw [sum_mul,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,sum_mul,← sum_add_distrib,sum_eq_single i]
  · rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,smul_smul,smul_smul,
      mul_comm (w i),A.same,A.same,smul_add]
  · intro j _ hj
    rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,smul_smul,smul_smul,
      mul_comm (w j),← smul_add,A.cross b c hj.symm,smul_zero]
  · simp

lemma square_zero (b : Bool) (w : ι → ℝ) (twice : ∀ i, A.move b i * A.move b i = 0) :
    A.diff b w * A.diff b w = 0 := by
  have he := A.anti b b w w
  simp only [twice,smul_zero,sum_const_zero,← two_smul ℝ] at he
  exact (smul_eq_zero.mp he).resolve_left (by norm_num)

lemma d_sq (h : ∀ i, A.move false i * A.move false i = 0) : A.d * A.d = 0 :=
  A.square_zero _ _ h
lemma delta_sq (w : ι → ℝ) (h : ∀ i, A.move true i * A.move true i = 0) :
    A.delta w * A.delta w = 0 := A.square_zero _ _ h

lemma homotopy (w : ι → ℝ) :
    A.d * A.delta w + A.delta w * A.d = A.classOp w := by
  simpa only [one_mul,A.gysin] using A.anti false true (fun _ => 1) w

end StarMaps
end Speyer
