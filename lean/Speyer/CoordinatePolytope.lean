import Speyer.CoordinateFace

noncomputable section
namespace Speyer
open Matroid Set
open scoped Classical
variable {α : Type} [Finite α] {M P : Matroid α} {U J : Set α} {x : α → ℝ}

omit [Finite α] in
lemma ray_union (hd : Disjoint U J) : ray (U ∪ J) = ray U + ray J := by
  ext i
  by_cases hi : i ∈ U
  · simp [ray,hi,disjoint_left.mp hd hi]
  · simp [ray,indicator,hi]

lemma lift_polytope (hi : M.Indep J) (hx : x ∈ basePolytope (M ／ J)) :
    x + ray J ∈ basePolytope M ∧ score J (x + ray J) = (J.ncard : ℝ) := by
  suffices hh : basePolytope (M ／ J) ⊆ {y | y + ray J ∈ basePolytope M} by
    refine ⟨hh hx,?_⟩
    rw [map_add,score_ray,inter_self,add_eq_right]
    apply polytope_level _ _ _ _ hx
    intro V hv
    have hd := (hi.contract_isBase_iff.mp hv).2
    rw [score_ray,hd.symm.inter_eq,ncard_empty,Nat.cast_zero]
  apply convexHull_min
  · rintro _ ⟨U,hu,rfl⟩
    obtain ⟨hu,hd⟩ := hi.contract_isBase_iff.mp hu
    change ray U + ray J ∈ basePolytope M
    rw [← ray_union hd]
    exact vertex_mem hu
  · intro y hy z hz u v hu hv he
    change u • y + v • z + ray J ∈ basePolytope M
    rw [show u • y + v • z + ray J = u • (y + ray J) + v • (z + ray J) by
      rw [smul_add,smul_add,add_add_add_comm,← add_smul,he,one_smul]]
    exact (show Convex ℝ (basePolytope M) from convex_convexHull _ _) hy hz hu hv he

/-- Equality in the coordinate bound forces every vertex of a convex
combination with positive weight to contain J. -/
lemma polytope_on_face (hx : x ∈ basePolytope M) (he : score J x = (J.ncard : ℝ)) :
    M.Indep J ∧ x - ray J ∈ basePolytope (M ／ J) := by
  let a := (J.ncard : ℝ)
  let C := {y | score J y ≤ a ∧ (score J y = a → M.Indep J ∧
    y - ray J ∈ basePolytope (M ／ J))}
  suffices h : basePolytope M ⊆ C from (h hx).2 he
  apply convexHull_min
  · rintro _ ⟨U,hu,rfl⟩
    change M.IsBase U at hu
    change ray U ∈ C
    refine ⟨by rw [score_ray,inter_comm,← score_ray]; exact score_bound _ _,fun h => ?_⟩
    rw [score_ray,inter_comm,← score_ray] at h
    have hs := score_full.mp h
    refine ⟨hu.indep.subset hs,?_⟩
    have hr : ray U - ray J = ray (U \ J) := by
      rw [sub_eq_iff_eq_add,← ray_union disjoint_sdiff_left,diff_union_of_subset hs]
    rw [hr]
    exact vertex_mem (base_drop hs hu)
  · intro y hy z hz u v hu hv e
    obtain ⟨h₁,h₂⟩ := hy
    obtain ⟨h₃,h₄⟩ := hz
    rcases hu.eq_or_lt with rfl|hu
    · simp only [zero_add] at e
      simpa only [e,zero_smul,zero_add,one_smul] using (show z ∈ C from ⟨h₃,h₄⟩)
    rcases hv.eq_or_lt with rfl|hv
    · simp only [add_zero] at e
      simpa only [e,zero_smul,add_zero,one_smul] using (show y ∈ C from ⟨h₁,h₂⟩)
    have h₅ := mul_le_mul_of_nonneg_left h₁ hu.le
    have h₆ := mul_le_mul_of_nonneg_left h₃ hv.le
    have hh := congrArg (fun w : ℝ => w*a) e
    dsimp only at hh
    change score J _ ≤ a ∧ (score J _ = a → _)
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    refine ⟨by linarith,fun he => ?_⟩
    have hy := h₂ (mul_left_cancel₀ hu.ne' (by linarith : u * score J y = u*a))
    have hz := h₄ (mul_left_cancel₀ hv.ne' (by linarith : v * score J z = v*a))
    refine ⟨hy.1,?_⟩
    rw [show u • y + v • z - ray J = u • (y - ray J) + v • (z - ray J) by
      rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,e,one_smul]]
    exact (show Convex ℝ (basePolytope (M ／ J)) from convex_convexHull _ _) hy.2 hz.2 hu.le hv.le e

lemma contracted_iff (hj : J ⊆ M.coloops) :
    x ∈ basePolytope (M ／ J) ↔ x + ray J ∈ basePolytope M := by
  refine ⟨fun h => (lift_polytope (coloop_indep hj) h).1,fun h => ?_⟩
  have he : score J (x + ray J) = (J.ncard : ℝ) := polytope_level _ _ (fun U hu => by
    rw [score_ray,inter_comm,← score_ray,score_full];exact hj.trans hu.coloops_subset) _ h
  simpa only [add_sub_cancel_right] using (polytope_on_face h he).2

end Speyer
