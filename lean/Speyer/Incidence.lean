import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! The resolvent computation takes place over an arbitrary commutative
ring. Clearing 1+u avoids localization, even for the specialization u = -1. -/
noncomputable section
namespace Speyer.Incidence
open IncidenceAlgebra Finset
variable {F R : Type*} [PartialOrder F] [LocallyFiniteOrder F] [DecidableEq F] [DecidableLE F]
  [CommRing R] (r : F → ℕ)

def twist (x : R) (f : IncidenceAlgebra R F) : IncidenceAlgebra R F :=
  ⟨fun a b => x ^ (r b - r a) * f a b, fun _ _ h => by dsimp only; rw [apply_eq_zero_of_not_le h,mul_zero]⟩

omit [LocallyFiniteOrder F] [DecidableLE F] in
lemma twist_one (x : R) : twist r x 1 = 1 := by
  ext a b
  simp [twist,one_apply,mul_ite]
  split <;> simp_all

omit [DecidableEq F] [DecidableLE F] in
lemma twist_mul (hr : StrictMono r) (x : R) (f g : IncidenceAlgebra R F) :
    twist r x (f * g) = twist r x f * twist r x g := by
  ext a b
  simp only [twist,mul_apply,coe_mk,mul_sum]
  apply sum_congr rfl
  intro i hi
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  rw [show r b - r a = (r i - r a) + (r b - r i) by
    have := hr.monotone hl
    have := hr.monotone hu
    omega, pow_add]
  ring

/-- The basis contribution of a first jump, including jumps to the final flat. -/
def jump (u : R) : IncidenceAlgebra R F :=
  ⟨fun a b => if a ≤ b then (∑ i ∈ range (r b - r a), (-u)^i) - (if a=b then 0 else 1)
    else 0, fun _ _ h => if_neg h⟩

omit [LocallyFiniteOrder F] in
lemma jump_diag (u : R) (a : F) : jump r u a a = 0 := by simp [jump]

lemma jump_identity (u : R) :
    (1+u) • ((1 : IncidenceAlgebra R F) - jump r u) =
      twist r (-u) (zeta R) + u • zeta R := by
  ext a b hab
  simp only [constSMul_apply,smul_eq_mul,sub_apply,one_apply,jump,add_apply,
    twist,coe_mk,zeta_of_le hab,if_pos hab,mul_one]
  by_cases h : a = b
  · subst b; simp
  rw [if_neg h,if_neg h]
  have hh := mul_neg_geom_sum (-u) (r b - r a)
  rw [sub_neg_eq_add] at hh
  calc
    _ = (1+u) - (1+u) * (∑ i ∈ range (r b - r a), (-u)^i) := by ring
    _ = _ := by rw [hh]; ring

omit [DecidableLE F] in
lemma pow_vanish (hr : StrictMono r) {T : IncidenceAlgebra R F} (h : ∀ a, T a a = 0)
    (n : ℕ) (a b : F) (hn : r b < r a + n) : (T ^ n) a b = 0 := by
  induction n generalizing a with
  | zero =>
    rw [pow_zero,one_apply,if_neg]
    intro he; subst b; omega
  | succ n ih =>
    rw [pow_succ',mul_apply]
    apply sum_eq_zero
    intro i hi
    rcases (mem_Icc.mp hi).1.eq_or_lt with rfl|hl
    · rw [h,zero_mul]
    · rw [ih i (by have := hr hl; omega),mul_zero]

def series (n : ℕ) (T : IncidenceAlgebra R F) := ∑ i ∈ range (n+1), T ^ i

omit [DecidableLE F] in
lemma resolvent (hr : StrictMono r) {n : ℕ} (hn : ∀ a, r a ≤ n)
    {T : IncidenceAlgebra R F} (h : ∀ a, T a a = 0) : (1 - T) * series n T = 1 := by
  have hh : T ^ (n+1) = 0 := by
    ext a b
    exact pow_vanish r hr h _ a b (by have := hn b; omega)
  rw [series,mul_neg_geom_sum,hh,sub_zero]

def hilbert (n : ℕ) (u : R) : IncidenceAlgebra R F := series n (jump r u) * zeta R

theorem hilbert_recurrence (hr : StrictMono r) {n : ℕ} (hn : ∀ a, r a ≤ n) (u : R) :
    hilbert r n u = zeta R + jump r u * hilbert r n u := by
  have he : (1 - jump r u) * hilbert r n u = zeta R := by
    rw [hilbert, ← mul_assoc, resolvent r hr hn (jump_diag r u),one_mul]
  rw [sub_mul,one_mul] at he
  exact sub_eq_iff_eq_add.mp he

/-- Left and right factors must keep their order. The cancellation uses only
the weighted Möbius inverse on the left. -/
theorem resolvent_identity (hr : StrictMono r) (u : R) {H W : IncidenceAlgebra R F}
    (hH : H = zeta R + jump r u * H) (hW : (1 - u • (H-1)) * W = 1) :
    (1+u) • ((H-1) * W) = twist r (-u) (mu R) * zeta R - 1 := by
  have sm (a b : IncidenceAlgebra R F) (z : R) : a * (z • b) = z • (a * b) := by
    ext i j
    simp only [mul_apply,constSMul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..
  let Z : IncidenceAlgebra R F := zeta R
  let Y := twist r (-u) Z
  let X := twist r (-u) (mu R) * Z
  have hi : twist r (-u) (mu R) * Y = 1 := by
    rw [show Y = twist r (-u) (zeta R) from rfl,← twist_mul r hr,mu_mul_zeta,twist_one]
  have ht : (1 - jump r u) * H = Z := by
    rw [sub_mul,one_mul,sub_eq_iff_eq_add]; exact hH
  have hu : (Y + u • Z) * H = (1+u) • Z := by
    rw [show Y + u • Z = (1+u) • (1-jump r u) from (jump_identity r u).symm,
      smul_mul_assoc,ht]
  have hv := congrArg (fun T => twist r (-u) (mu R) * T) hu
  dsimp only at hv
  rw [← mul_assoc, mul_add,hi,sm,sm] at hv
  change (1 + u • X) * H = (1+u) • X at hv
  have hx : (X-1) * (1 - u • (H-1)) = (1+u) • (H-1) := by
    rw [add_mul, one_mul,smul_mul_assoc,add_smul,one_smul] at hv
    rw [mul_sub,mul_one,sm,sub_mul,one_mul,mul_sub,mul_one,
      smul_sub,smul_sub,add_smul,one_smul,smul_sub]
    calc
      _ = (X + u • X) - u • (X * H) - 1 + (u • H - u • (1 : IncidenceAlgebra R F)) := by abel
      _ = _ := by rw [← hv]; abel
  rw [← smul_mul_assoc,← hx,mul_assoc,hW,mul_one]

theorem characteristic (hr : StrictMono r) {n : ℕ} (hn : ∀ a, r a ≤ n) (u : R)
    {H : IncidenceAlgebra R F} (hH : H = zeta R + jump r u * H) {a b : F} (hab : a < b) :
    (1+u) * ((H-1) * series n (u • (H-1)) : IncidenceAlgebra R F) a b =
      ∑ i ∈ Icc a b, (-u) ^ (r i - r a) * mu R a i := by
  have hd (x : F) : (u • (H-1)) x x = 0 := by
    have he := congrArg (fun T : IncidenceAlgebra R F => T x x) hH
    simp [jump_diag] at he
    simp [constSMul_apply,sub_apply,he]
  have he := resolvent_identity r hr u hH (resolvent r hr hn hd)
  have he' := congrArg (fun T : IncidenceAlgebra R F => T a b) he
  simp only [constSMul_apply,smul_eq_mul,sub_apply,one_apply,if_neg hab.ne,sub_zero] at he'
  rw [he',mul_apply]
  apply sum_congr rfl
  intro i hi
  rw [zeta_of_le (mem_Icc.mp hi).2,mul_one]
  rfl

end Speyer.Incidence
