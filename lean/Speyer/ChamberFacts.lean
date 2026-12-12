import Speyer.Chamber

/-! Agreement of the chart selection condition with intersection of
relative interiors. Strict concavity follows from the supporting planes
used for the maximum and uniqueness proofs. -/
noncomputable section
namespace Speyer.Chart
open Finset Filter Topology
open scoped Classical
variable {ι κ : Type} [Fintype ι] [Fintype κ] {C : Chart ι κ}
    {σ : Finset ι} (w : κ → ℝ)

theorem selected_iff : C.selected σ ↔ IsCompact (C.region σ) ∧
    ∃ x ∈ C.region σ, C.inside x ∧ support x = σ := by
  refine ⟨?_,fun ⟨h,x,hx,hi,_⟩ => ⟨h,x,hx,hi⟩⟩
  rintro ⟨h,x,hx,hi⟩
  let y (t : ℝ) (i : ι) := x i + if i ∈ σ then t else 0
  have cy : Continuous y := by
    apply continuous_pi
    intro i
    unfold y;split <;> fun_prop
  have h0 : y 0 = x := by ext; simp [y]
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), C.inside (y t) := by
    refine eventually_all.mpr fun j => ?_
    exact ((C.slack_cont j).comp cy).continuousAt.eventually (lt_mem_nhds (by
      change 0 < C.slack (y 0) j
      rw [h0]; exact hi j))
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,ht'⟩ := ((eventually_nhdsWithin_of_eventually_nhds hev).and he).exists
  have hz (i) (hi : i ∉ σ) : y t i = 0 := by simp [y,hi,hx.2.1 i hi]
  have hp (i) (hi : i ∈ σ) : 0 < y t i := by
    simp only [y,if_pos hi]; exact add_pos_of_nonneg_of_pos (hx.1 i) ht'
  refine ⟨h,y t,⟨fun i => ?_,hz,fun j => (ht j).le⟩,ht,?_⟩
  · by_cases hi : i ∈ σ
    · exact (hp i hi).le
    · exact (hz i hi).ge
  · ext i
    by_cases hi : i ∈ σ
    · simp [support,hi,hp i hi]
    · simp [support,hi,hz i hi]

def domain (C : Chart ι κ) (σ : Finset ι) := {x | supported σ x ∧ C.inside x}

lemma domain_convex (C : Chart ι κ) (σ : Finset ι) : Convex ℝ (C.domain σ) := by
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ a b ha hb he
  refine ⟨fun i hi => by simp [hx i hi,hy i hi],fun j => ?_⟩
  have hd : C.slack (a • x + b • y) j = a * C.slack x j + b * C.slack y j := by
    simp only [slack,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib,
      mul_add,mul_sum,← mul_assoc]
    linear_combination -C.offset j * he
  rw [hd]
  rcases ha.eq_or_lt with rfl|ha
  · simp only [zero_add] at he
    simpa [he] using hy' j
  exact add_pos_of_pos_of_nonneg (mul_pos ha (hx' j)) (mul_nonneg hb (hy' j).le)

theorem strict_concave (hs : σ ∈ C.fan) : StrictConcaveOn ℝ (C.domain σ) (C.φ w) := by
  refine ⟨C.domain_convex σ,?_⟩
  intro x hx y hy hne a b ha hb he
  let z := a • x + b • y
  have hz : z ∈ C.domain σ := C.domain_convex σ hx hy ha.le hb.le he
  have hzx : z ≠ x := by
    intro heq
    apply hne
    apply funext
    intro i
    have hh := congrFun heq i
    simp only [z,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hh
    apply mul_left_cancel₀ hb.ne'
    linear_combination x i * he - hh
  have hx' := mul_lt_mul_of_pos_left (C.strict_support w hs hz.2 hx.2 hz.1 hx.1 hzx) ha
  have hy' := mul_le_mul_of_nonneg_left (C.support_line w hz.2 hy.2) hb.le
  have h := add_lt_add_of_lt_of_le hx' hy'
  have hh : ∑ i, (a * ((x i - z i) * C.grad w z i) + b * ((y i - z i) * C.grad w z i)) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rw [← mul_assoc,← mul_assoc,← add_mul]
    suffices a * (x i - z i) + b * (y i - z i) = 0 by rw [this,zero_mul]
    rw [mul_sub,mul_sub,sub_add_sub_comm,← add_mul,he,one_mul]
    exact sub_self _
  rw [mul_sum,mul_sum,← sum_add_distrib,hh] at h
  change a * C.φ w x + b * C.φ w y < C.φ w z
  linear_combination h + C.φ w z * he

end Speyer.Chart
