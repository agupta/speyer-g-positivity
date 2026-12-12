import Speyer.Maxima

/-! A finite grid argument replaces the semialgebraic dimension argument.
Each exceptional event excludes at most one translate in a suitable direction. -/
noncomputable section
namespace Speyer
open Finset
open scoped Classical
variable {ι κ : Type} [Fintype ι] [Fintype κ]

omit [Fintype ι] [Fintype κ] in
lemma avoid_grid (S : Finset ι) (bad : ι → (κ → ℝ) → Prop)
    (thin : ∀ i ∈ S, ∃ d : κ → ℝ, ∀ w : κ → ℝ, ∀ a b : ℝ,
      bad i (w + a • d) → bad i (w + b • d) → a = b) :
    ∃ B : Finset (κ → ℝ), ∀ w, ∃ v ∈ B, ∀ i ∈ S, ¬bad i (w + v) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨{0},fun _ => ⟨0,by simp⟩⟩
  | @insert i S _ ih =>
    obtain ⟨d,hd⟩ := thin i (mem_insert_self ..)
    obtain ⟨B,hB⟩ := ih (fun j hj => thin j (mem_insert_of_mem hj))
    let T := range (B.card+1)
    refine ⟨(T ×ˢ B).image (fun t => (t.1 : ℝ) • d + t.2),fun w => ?_⟩
    by_contra hn
    have hh (n : ℕ) : ∃ v ∈ B, ∀ j ∈ S, ¬bad j (w + (n:ℝ) • d + v) := hB _
    choose v hv ho using hh
    have hb (n) (hn' : n ∈ T) : bad i (w + v n + (n:ℝ) • d) := by
      by_contra h
      apply hn
      refine ⟨_,mem_image.mpr ⟨(n,v n),mem_product.mpr ⟨hn',hv n⟩,rfl⟩,?_⟩
      rw [forall_mem_insert,← add_assoc,add_right_comm w]
      exact ⟨h,by rw [add_right_comm w]; exact ho n⟩
    obtain ⟨a,ha,b,hb',hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (show B.card < T.card by simp [T]) (f := v) (fun n _ => hv n)
    have h := hb a ha
    rw [he] at h
    exact hne (by exact_mod_cast hd _ a b h (hb b hb'))

namespace Chart
variable (C : Chart ι κ)

def Generic (w : κ → ℝ) := ∀ σ ∈ C.fan, ∀ i ∉ σ, insert i σ ∈ C.fan →
  ∀ x, C.optimal w σ x → C.grad w x i ≠ 0

def bad (t : Finset ι × ι) (w : κ → ℝ) :=
  ∃ x, C.optimal w t.1 x ∧ C.grad w x t.2 = 0

lemma grad_add (w d : κ → ℝ) (a : ℝ) (x : ι → ℝ) (i : ι) :
    C.grad (w + a • d) x i = C.grad w x i + a * ∑ j, d j * C.slope j i := by
  unfold grad weight
  rw [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun j _ => by simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring

theorem generic_exists : ∃ w, (∀ j, 0 < w j) ∧ C.Generic w := by
  let S := (univ : Finset (Finset ι × ι)).filter
    (fun t => t.1 ∈ C.fan ∧ t.2 ∉ t.1 ∧ insert t.2 t.1 ∈ C.fan)
  have ht (t) (h : t ∈ S) : ∃ d : κ → ℝ, ∀ w : κ → ℝ, ∀ a b : ℝ,
      C.bad t (w + a • d) → C.bad t (w + b • d) → a = b := by
    obtain ⟨σ,i⟩ := t
    obtain ⟨hs,hi,hj⟩ := (mem_filter.mp h).2
    obtain ⟨d,hd⟩ := C.separate _ hj i (mem_insert_self ..)
    refine ⟨d,fun w a b => ?_⟩
    have he (r : ℝ) (x) (hx : C.optimal (w + r • d) σ x) : C.optimal w σ x := by
      refine ⟨hx.1,hx.2.1,fun k hk => ?_⟩
      have hh := hx.2.2 k hk
      have hki : k ≠ i := fun e => hi (e ▸ hk)
      rwa [C.grad_add,hd k (mem_insert_of_mem hk),if_neg hki,mul_zero,add_zero] at hh
    rintro ⟨x,hx,hx'⟩ ⟨y,hy,hy'⟩
    have hh := (he a x hx).unique (he b y hy) hs
    subst y
    change C.grad _ _ i = 0 at hx' hy'
    rw [grad_add,hd i (mem_insert_self ..),if_pos rfl,mul_one] at hx' hy'
    exact add_left_cancel (hx'.trans hy'.symm)
  obtain ⟨B,hB⟩ := avoid_grid S C.bad ht
  have aux (j : κ) : ∃ b : ℝ, ∀ v ∈ B, -v j ≤ b := by
    obtain ⟨b,hb⟩ := (B.finite_toSet.image fun v => -v j).bddAbove
    exact ⟨b,fun v hv => hb ⟨v,hv,rfl⟩⟩
  choose b hb using aux
  let u := fun j => b j + 1
  obtain ⟨v,hv,he⟩ := hB u
  refine ⟨u+v,fun j => ?_,fun σ hs i hi hj x hx hz => ?_⟩
  · change 0 < b j + 1 + v j
    linarith [hb j v hv]
  · exact he (σ,i) (mem_filter.mpr ⟨mem_univ _,hs,hi,hj⟩) ⟨x,hx,hz⟩

end Chart
end Speyer
