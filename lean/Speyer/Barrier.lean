import Speyer.Euler
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A chart uses nonnegative coefficients of the rays of a simplicial
cone. The facet slack differentials have a left inverse on every chart.
We perturb the log barrier by a positive linear combination of slacks. -/
noncomputable section
namespace Speyer
open Finset Filter Topology
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]

structure Chart (ι κ : Type) [Fintype ι] [Fintype κ] where
  fan : Finset (Finset ι)
  down : Downward fan
  offset : κ → ℝ
  slope : κ → ι → ℝ
  separate : ∀ σ ∈ fan, ∀ i ∈ σ, ∃ d : κ → ℝ,
    ∀ k ∈ σ, ∑ j, d j * slope j k = if k = i then 1 else 0

namespace Chart
variable (C : Chart ι κ) (w : κ → ℝ)

def slack (x : ι → ℝ) (j : κ) := C.offset j + ∑ i, x i * C.slope j i
def inside (x : ι → ℝ) := ∀ j, 0 < C.slack x j
def supported (σ : Finset ι) (x : ι → ℝ) := ∀ i, i ∉ σ → x i = 0

def region (σ : Finset ι) : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ supported σ x ∧ ∀ j, 0 ≤ C.slack x j}

def selected (σ : Finset ι) :=
  IsCompact (C.region σ) ∧ ∃ x ∈ C.region σ, C.inside x

def φ (x : ι → ℝ) := ∑ j, (Real.log (C.slack x j) + w j * C.slack x j)
def weight (x : ι → ℝ) (j : κ) := (C.slack x j)⁻¹ + w j
def grad (x : ι → ℝ) (i : ι) := ∑ j, C.weight w x j * C.slope j i

def optimal (σ : Finset ι) (x : ι → ℝ) :=
  x ∈ C.region σ ∧ C.inside x ∧ ∀ i ∈ σ, C.grad w x i ≤ 0 ∧ (0 < x i → C.grad w x i = 0)

lemma slack_cont (j : κ) : Continuous fun x => C.slack x j := by
  unfold slack; fun_prop

lemma closed (σ : Finset ι) : IsClosed (C.region σ) := by
  have ha : IsClosed {x : ι → ℝ | ∀ i, 0 ≤ x i} := by
    rw [Set.setOf_forall]; exact isClosed_iInter fun _ => isClosed_le continuous_const (continuous_apply _)
  have hb : IsClosed {x | supported σ x} := by
    simp only [supported,Set.setOf_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (continuous_apply _) continuous_const
  have hc : IsClosed {x | ∀ j, 0 ≤ C.slack x j} := by
    rw [Set.setOf_forall]; exact isClosed_iInter fun j => isClosed_le continuous_const (C.slack_cont j)
  exact ha.inter (hb.inter hc)

lemma dot (x : ι → ℝ) (d : κ → ℝ) :
    ∑ j, d j * (C.slack x j - C.offset j) = ∑ i, x i * ∑ j, d j * C.slope j i := by
  simp only [slack,add_sub_cancel_left,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

lemma recovery {σ} (hs : σ ∈ C.fan) :
    ∃ f : (κ → ℝ) → (ι → ℝ), Continuous f ∧ ∀ x, supported σ x → f (C.slack x) = x := by
  have aux (i : ι) : ∃ d : κ → ℝ, ∀ k ∈ σ,
      ∑ j, d j * C.slope j k = if k = i then 1 else 0 := by
    by_cases h : i ∈ σ
    · exact C.separate σ hs i h
    · exact ⟨0,fun k hk => by simp [show k ≠ i by rintro rfl; contradiction]⟩
  choose d hd using aux
  refine ⟨fun y i => ∑ j, d i j * (y j - C.offset j),by fun_prop,fun x hx => ?_⟩
  funext i
  dsimp only
  rw [C.dot]
  calc
    _ = ∑ k, if k = i then x k else 0 := by
      refine sum_congr rfl fun k _ => ?_
      by_cases h : k ∈ σ
      · rw [hd i k h]; split <;> simp
      · simp [hx k h]
    _ = x i := by simp

lemma tangent (x y : ι → ℝ) :
    ∑ j, C.weight w x j * (C.slack y j - C.slack x j) =
    ∑ i, (y i - x i) * C.grad w x i := by
  simp_rw [show ∀ j, C.slack y j - C.slack x j =
    (C.slack y j - C.offset j) - (C.slack x j - C.offset j) by intros;ring,
    mul_sub,sub_mul,sum_sub_distrib]
  have h (z) := C.dot z (C.weight w x)
  simp only [mul_sub,sum_sub_distrib] at h
  rw [h,h]; rfl

lemma support_line {x y : ι → ℝ} (hx : C.inside x) (hy : C.inside y) :
    C.φ w y - C.φ w x ≤ ∑ i, (y i - x i) * C.grad w x i := by
  rw [← C.tangent,φ,φ,← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  have h := Real.log_le_sub_one_of_pos (div_pos (hy j) (hx j))
  rw [Real.log_div (hy j).ne' (hx j).ne',div_eq_mul_inv] at h
  unfold weight
  nlinarith [inv_mul_cancel₀ (hx j).ne']

lemma strict_support {σ} (hs : σ ∈ C.fan) {x y : ι → ℝ} (hx : C.inside x)
    (hy : C.inside y) (hu : supported σ x) (hv : supported σ y) (hne : x ≠ y) :
    C.φ w y - C.φ w x < ∑ i, (y i - x i) * C.grad w x i := by
  rw [← C.tangent,φ,φ,← sum_sub_distrib]
  apply sum_lt_sum
  · intro j _
    have h := Real.log_le_sub_one_of_pos (div_pos (hy j) (hx j))
    rw [Real.log_div (hy j).ne' (hx j).ne',div_eq_mul_inv] at h
    unfold weight
    nlinarith [inv_mul_cancel₀ (hx j).ne']
  have hn : ∃ j, C.slack y j ≠ C.slack x j := by
    by_contra! h
    obtain ⟨f,_,hf⟩ := C.recovery hs
    exact hne ((hf _ hu).symm.trans ((congrArg f (funext h).symm).trans (hf _ hv)))
  obtain ⟨j,hj⟩ := hn
  refine ⟨j,mem_univ _,?_⟩
  have hh := Real.log_lt_sub_one_of_pos (div_pos (hy j) (hx j))
    (mt (div_eq_one_iff_eq (hx j).ne').mp hj)
  rw [Real.log_div (hy j).ne' (hx j).ne',div_eq_mul_inv] at hh
  unfold weight
  nlinarith [inv_mul_cancel₀ (hx j).ne']

variable {C w} {σ : Finset ι} {x y : ι → ℝ}

lemma optimal.tangent_nonpos (hx : C.optimal w σ x) (hy : y ∈ C.region σ) :
    ∑ i, (y i-x i) * C.grad w x i ≤ 0 := by
  apply sum_nonpos
  intro i _
  by_cases hi : i ∈ σ
  · rcases (hx.1.1 i).eq_or_lt with he|hl
    · rw [← he,sub_zero]; exact mul_nonpos_of_nonneg_of_nonpos (hy.1 i) (hx.2.2 i hi).1
    · rw [(hx.2.2 i hi).2 hl,mul_zero]
  · simp [hx.1.2.1 i hi,hy.2.1 i hi]

lemma optimal.unique (hx : C.optimal w σ x) (hy : C.optimal w σ y) (hs : σ ∈ C.fan) : x = y := by
  by_contra hn
  have h₁ := (C.strict_support w hs hx.2.1 hy.2.1 hx.1.2.1 hy.1.2.1 hn).trans_le
    (hx.tangent_nonpos hy.1)
  have h₂ := (C.support_line w hy.2.1 hx.2.1).trans (hy.tangent_nonpos hx.1)
  linarith

/-- A positive functional bounding all slacks implies compactness.
This excludes maxima on unbounded cells without a recession-cone theorem. -/
lemma optimal.selected (hx : C.optimal w σ x) (hw : ∀ j, 0 < w j) (hs : σ ∈ C.fan) :
    C.selected σ := by
  have hp (j) : 0 < C.weight w x j := add_pos (inv_pos.mpr (hx.2.1 j)) (hw j)
  let a := ∑ j, C.weight w x j * C.slack x j
  let z (j) := a / C.weight w x j
  obtain ⟨f,hf,hr⟩ := C.recovery hs
  refine ⟨((isCompact_Icc (a := 0) (b := z)).image hf).of_isClosed_subset (C.closed σ) ?_,x,hx.1,hx.2.1⟩
  intro y hy
  refine ⟨C.slack y,⟨hy.2.2,?_⟩,hr y hy.2.1⟩
  intro j
  apply (le_div_iff₀ (hp j)).mpr
  rw [mul_comm]
  have h := hx.tangent_nonpos hy
  rw [← C.tangent] at h
  simp only [mul_sub,sum_sub_distrib,sub_nonpos] at h
  exact le_trans (single_le_sum (f := fun i => C.weight w x i * C.slack y i)
    (fun i _ => mul_nonneg (hp i).le (hy.2.2 i)) (mem_univ j)) h

end Chart
end Speyer
