import Speyer.Barrier

noncomputable section
namespace Speyer.Chart
open Finset Filter Topology
open scoped Classical
variable {ι κ : Type} [Fintype ι] [Fintype κ] {C : Chart ι κ}
    {σ : Finset ι} {x : ι → ℝ} (w : κ → ℝ)

/-- Exponentiating gives a continuous objective which vanishes on the wall. -/
def objective (C : Chart ι κ) (w : κ → ℝ) (x : ι → ℝ) :=
  ∏ j, (C.slack x j * Real.exp (w j * C.slack x j))

lemma log_objective (hx : C.inside x) : Real.log (C.objective w x) = C.φ w x := by
  unfold objective φ
  rw [Real.log_prod (fun j _ => (mul_pos (hx j) (Real.exp_pos _)).ne')]
  exact sum_congr rfl fun j _ => by rw [Real.log_mul (hx j).ne' (Real.exp_pos _).ne',Real.log_exp]

lemma objective_pos (hx : C.inside x) : 0 < C.objective w x :=
  prod_pos fun j _ => mul_pos (hx j) (Real.exp_pos _)

lemma max_exists (h : C.selected σ) : ∃ x ∈ C.region σ, C.inside x ∧
    ∀ y ∈ C.region σ, C.inside y → C.φ w y ≤ C.φ w x := by
  obtain ⟨hc,z,hz,hi⟩ := h
  have ht : Continuous (C.objective w) := by unfold objective slack; fun_prop
  obtain ⟨x,hx,hm⟩ := hc.exists_isMaxOn ⟨z,hz⟩ ht.continuousOn
  have hp := (objective_pos w hi).trans_le (hm hz)
  have he : C.inside x := by
    intro j
    refine (hx.2.2 j).lt_of_ne fun hj => hp.ne ?_
    exact (prod_eq_zero (mem_univ j) (by rw [← hj,zero_mul])).symm
  refine ⟨x,hx,he,fun y hy hy' => ?_⟩
  rw [← log_objective w hy',← log_objective w he]
  exact Real.log_le_log (objective_pos w hy') (hm hy)

lemma necessary (hx : x ∈ C.region σ) (hi : C.inside x)
    (hm : ∀ y ∈ C.region σ, C.inside y → C.φ w y ≤ C.φ w x)
    (i : ι) (his : i ∈ σ) (a : ℝ) (ha : 0 < x i ∨ 0 ≤ a) : a * C.grad w x i ≤ 0 := by
  by_contra! hh
  let y (t : ℝ) (k : ι) := x k + if k = i then t*a else 0
  have h0 : y 0 = x := by ext; simp [y]
  have cy : Continuous y := by
    apply continuous_pi
    intro k
    unfold y; split <;> fun_prop
  have ev : ∀ᶠ t in 𝓝 (0 : ℝ), C.inside (y t) := by
    refine eventually_all.mpr fun j => ?_
    exact ((C.slack_cont j).comp cy).continuousAt.eventually (lt_mem_nhds (by
      change 0 < C.slack (y 0) j; rw [h0]; exact hi j))
  have cg : ContinuousAt (fun t => a * C.grad w (y t) i) 0 := by
    unfold grad weight
    have hc (j) : ContinuousAt (fun t => C.slack (y t) j) 0 := ((C.slack_cont j).comp cy).continuousAt
    have hn (j) : C.slack (y 0) j ≠ 0 := by rw [h0];exact (hi j).ne'
    fun_prop (disch := exact hn _)
  have eg : ∀ᶠ t in 𝓝 (0:ℝ), 0 < a * C.grad w (y t) i :=
    cg.eventually (lt_mem_nhds (by simpa only [h0]))
  have ey : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ y t i := by
    rcases ha with ha|ha
    · have hcy := (continuous_apply i).comp cy
      exact eventually_nhdsWithin_of_eventually_nhds
        (hcy.continuousAt.eventually (le_mem_nhds (by
          change 0 < y 0 i; rwa [h0])))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa [y] using add_nonneg (hx.1 i) (mul_nonneg (le_of_lt (show 0 < t from ht)) ha)
  obtain ⟨t,⟨⟨ht,hy⟩,hg⟩,ht'⟩ := (((ey.and (eventually_nhdsWithin_of_eventually_nhds ev)).and
    (eventually_nhdsWithin_of_eventually_nhds eg)).and self_mem_nhdsWithin).exists
  have hy' : y t ∈ C.region σ := by
    refine ⟨fun k => ?_,fun k hk => ?_,fun j => (hy j).le⟩
    · by_cases he : k = i
      · rwa [he]
      · simpa [y,he] using hx.1 k
    · have hn : k ≠ i := fun e => hk (e.symm ▸ his)
      simp [y,hn,hx.2.1 k hk]
  have he := (sub_nonneg.mpr (hm _ hy' hy)).trans (C.support_line w hy hi)
  rw [sum_eq_single i] at he
  · have hh' := mul_pos (show 0 < t from ht') hg
    rw [show y t i = x i + t*a by simp [y]] at he
    nlinarith
  · intro j _ hj; simp [y,hj]
  · simp

theorem selected.optimal (hs : C.selected σ) : ∃ x, C.optimal w σ x := by
  obtain ⟨x,hx,hi,hm⟩ := max_exists w hs
  refine ⟨x,hx,hi,fun i his => ?_⟩
  have hu := necessary w hx hi hm i his 1 (Or.inr zero_le_one)
  rw [one_mul] at hu
  refine ⟨hu,fun h => le_antisymm hu ?_⟩
  simpa using necessary w hx hi hm i his (-1) (Or.inl h)

end Speyer.Chart
