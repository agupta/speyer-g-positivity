import Speyer.Greedy
import Mathlib.Analysis.Convex.Topology

/-! A finite closed cover of a base polytope by matroid polytopes.
Cells lying in proper affine hyperplanes are redundant. Applied twice,
this shows that every cell lies in a connected cell for connected ground. -/
noncomputable section
namespace Speyer
open Matroid Set
open scoped Classical
variable {α : Type} [Finite α] {M P Q : Matroid α} {U S : Set α}

omit [Finite α] in
lemma vertex_mem (hu : M.IsBase U) : ray U ∈ basePolytope M :=
  subset_convexHull ℝ _ ⟨U,hu,rfl⟩

lemma closed_polytope (M : Matroid α) : IsClosed (basePolytope M) :=
  (({I | M.IsBase I} : Set (Set α)).toFinite.image ray).isClosed_convexHull

omit [Finite α] in
lemma polytope_level (f : (α → ℝ) →ₗ[ℝ] ℝ) (a : ℝ)
    (hf : ∀ U, M.IsBase U → f (ray U) = a) : ∀ x ∈ basePolytope M, f x = a := by
  change basePolytope M ⊆ {x | f x = a}
  apply convexHull_min
  · rintro _ ⟨U,hu,rfl⟩
    exact hf _ hu
  · intro x hx y hy u v _ _ he
    change f x = a at hx
    change f y = a at hy
    change f _ = a
    rw [map_add,map_smul,map_smul,hx,hy,smul_eq_mul,smul_eq_mul,← add_mul,he,one_mul]

/-- A level set containing C, with some point of B off the level set. -/
def ThinIn (C B : Set (α → ℝ)) :=
  ∃ (f : (α → ℝ) →ₗ[ℝ] ℝ) (a : ℝ), (∀ x ∈ C, f x = a) ∧ ∃ y ∈ B, f y ≠ a

omit [Finite α] in
lemma trim_cover {ι : Type} {B : Set (α → ℝ)} (hb : Convex ℝ B)
    (p : ι → Prop) (C : ι → Set (α → ℝ)) (hc : ∀ i, IsClosed (C i))
    (S : Finset ι) (cover : B ⊆ ⋃ i ∈ S, C i)
    (thin : ∀ i ∈ S, ¬p i → ThinIn (C i) B) :
    B ⊆ ⋃ i ∈ S.filter p, C i := by
  by_cases hall : ∀ i ∈ S, p i
  · rwa [Finset.filter_true_of_mem hall]
  push Not at hall
  obtain ⟨i,hi,hp⟩ := hall
  obtain ⟨f,a,ha,y,hy,he⟩ := thin i hi hp
  have ht : B ⊆ ⋃ j ∈ S.erase i, C j := by
    intro x hx
    have aux (z) (hz : z ∈ B) (hf : f z ≠ a) : z ∈ ⋃ j ∈ S.erase i, C j := by
      obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp (cover hz)
      exact mem_iUnion₂.mpr ⟨j,Finset.mem_erase.mpr ⟨by rintro rfl;exact hf (ha _ h),hj⟩,h⟩
    by_cases h : f x = a
    · have hs : openSegment ℝ x y ⊆ ⋃ j ∈ S.erase i, C j := by
        intro z hz
        apply aux z (hb.openSegment_subset hx hy hz)
        obtain ⟨u,v,_,hv,hv',rfl⟩ := hz
        rw [map_add,map_smul,map_smul,h,smul_eq_mul,smul_eq_mul]
        intro hz'
        apply he
        exact mul_left_cancel₀ hv.ne' (by linear_combination hz' - a * hv')
      apply closure_minimal hs (isClosed_biUnion_finset (fun j _ => hc j))
      rw [closure_openSegment]
      exact left_mem_segment ℝ x y
    · exact aux x hx h
  have hh : S.filter p = (S.erase i).filter p := by
    ext j
    by_cases h : j = i <;> simp [h,hp]
  rw [hh]
  exact trim_cover hb p C hc _ ht (fun j hj => thin j (Finset.mem_of_mem_erase hj))
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem hi

lemma score_ray (U S : Set α) : score U (ray S) = ((U ∩ S).ncard : ℝ) := by
  rw [score,LinearMap.sum_apply,Set.ncard_eq_toFinset_card (U ∩ S)]
  have he : (U ∩ S).toFinite.toFinset = U.toFinite.toFinset.filter (· ∈ S) := by
    ext; simp
  rw [he,← Finset.sum_boole]
  simp [ray,indicator]

lemma Cut.base_count (hs : Cut P S) (hS : S ⊆ P.E) (hu : P.IsBase U) : (U ∩ S).ncard = rk P S := by
  have he := hs U hu.subset_ground
  have hk : rk P U = rank P := by rw [rk_basis hu.indep.isBasis_self,rank,rk_basis
    (isBasis_ground_iff.mpr hu)]
  have h₁ := rk_mono P (inter_subset_right (s := U) (t := S))
  have h₂ := rk_mono P (show U \ S ⊆ P.E \ S from diff_subset_diff_left hu.subset_ground)
  rw [rk_basis (hu.indep.inter_right S).isBasis_self] at he h₁
  have h₃ := hs.full hS
  omega

lemma thin_disconnected (hm : Connected M) (he : P.E = M.E) (hp : ¬ Connected P) :
    ThinIn (basePolytope P) (basePolytope M) := by
  obtain ⟨S,hs,⟨x,hx⟩,⟨y,hy,hy'⟩,hc⟩ := exists_cut (he.symm ▸ hm.1) hp
  refine ⟨score S,rk P S,polytope_level _ _ (fun U hu => by
    rw [score_ray,inter_comm,hc.base_count hs hu]),?_⟩
  by_contra! h
  obtain ⟨I,hI⟩ := M.exists_isBase
  obtain ⟨d,hd⟩ := Linked.all hm (⟨I,hI⟩ : Basis M) (he ▸ hs hx) (he ▸ hy)
  have heq (B : Basis M) : score B.val (ray S) = (rk P S : ℝ) := by
    rw [score_ray,inter_comm,← score_ray]
    exact h _ (vertex_mem B.property)
  have hh := hd (ray S)
  have hI' : score I (ray S) = (rk P S : ℝ) := heq ⟨I,hI⟩
  simp only [LinearMap.sub_apply,heq,hI',sub_self,mul_zero,Finset.sum_const_zero] at hh
  simp [ray,hx,hy'] at hh


def evaluate (w : α → ℝ) : (α → ℝ) →ₗ[ℝ] ℝ :=
  ∑ e ∈ (Set.univ : Set α).toFinite.toFinset, w e • LinearMap.proj e

lemma evaluate_ray (w : α → ℝ) (U : Set α) : evaluate w (ray U) = score U w := by
  rw [evaluate,score,LinearMap.sum_apply,LinearMap.sum_apply]
  have hs : U.toFinite.toFinset ⊆ (Set.univ : Set α).toFinite.toFinset := by simp
  rw [← Finset.sum_subset hs (f := fun e => (w e • LinearMap.proj (R := ℝ)
    (φ := fun _ : α => ℝ) e) (ray U)) (by intro i _ hi; simp [ray,show i ∉ U by simpa using hi])]
  apply Finset.sum_congr rfl
  intro i hi
  simp [ray,show i ∈ U by simpa using hi]

lemma Face.thin (hf : Face Q P) (hne : Q ≠ P) : ThinIn (basePolytope Q) (basePolytope P) := by
  obtain ⟨w,hw⟩ := hf.maximizers
  obtain ⟨U,hu⟩ := Q.exists_isBase
  obtain ⟨hp,hm⟩ := (hw U).mp hu
  refine ⟨evaluate w,score U w,polytope_level _ _ (fun V hv => ?_),?_⟩
  · rw [evaluate_ray]
    exact le_antisymm (hm V ((hw V).mp hv).1) (((hw V).mp hv).2 _ hp)
  · by_contra! h
    apply hne
    refine ext_isBase hf.1 fun V _ => ⟨fun hv => ((hw V).mp hv).1,fun hv => (hw V).mpr ⟨hv,?_⟩⟩
    rw [← evaluate_ray,h _ (vertex_mem hv)]
    exact hm

theorem pure_of_connected (hm : Connected M) (C : Finset (Matroid α))
    (ground : ∀ P ∈ C, P.E = M.E)
    (cover : ⋃ P ∈ C, basePolytope P = basePolytope M)
    (meets : ∀ P ∈ C, ∀ Q ∈ C, (basePolytope P ∩ basePolytope Q).Nonempty →
      ∃ R ∈ C, Face R P ∧ Face R Q ∧ basePolytope P ∩ basePolytope Q = basePolytope R)
    (Q : Matroid α) (hq : Q ∈ C) : ∃ P ∈ C, Face Q P ∧ c P = c M := by
  have hh := trim_cover (show Convex ℝ (basePolytope M) from convex_convexHull _ _)
    Connected basePolytope closed_polytope C cover.ge (fun P hp => thin_disconnected hm (ground P hp))
  have hs : basePolytope Q ⊆ basePolytope M := by
    rw [← cover]
    exact fun _ hx => mem_iUnion₂.mpr ⟨Q,hq,hx⟩
  let D := fun P => basePolytope P ∩ basePolytope Q
  have hd : basePolytope Q ⊆ ⋃ P ∈ C.filter Connected, D P := by
    intro x hx
    obtain ⟨P,hp,he⟩ := mem_iUnion₂.mp (hh (hs hx))
    exact mem_iUnion₂.mpr ⟨P,hp,he,hx⟩
  have ht := trim_cover (show Convex ℝ (basePolytope Q) from convex_convexHull _ _)
    (Face Q) D (fun P => (closed_polytope P).inter (closed_polytope Q)) _ hd
  obtain ⟨U,hu⟩ := Q.exists_isBase
  have thin : ∀ P ∈ C.filter Connected, ¬ Face Q P → ThinIn (D P) (basePolytope Q) := by
    intro P hp hn
    by_cases h : (D P).Nonempty
    · obtain ⟨R,_,hr,hf,he⟩ := meets P (Finset.mem_filter.mp hp).1 Q hq h
      unfold D
      rw [he]
      exact hf.thin (by rintro rfl; contradiction)
    · exact ⟨0,1,fun x hx => (h ⟨x,hx⟩).elim,_,vertex_mem hu,by simp⟩
  obtain ⟨P,hp,_⟩ := mem_iUnion₂.mp (ht thin (vertex_mem hu))
  obtain ⟨hp,hf⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp,hc⟩ := Finset.mem_filter.mp hp
  exact ⟨P,hp,hf,hc.count.trans hm.count.symm⟩

end Speyer
