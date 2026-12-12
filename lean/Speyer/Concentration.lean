import Speyer.PrimitiveHodge

noncomputable section
namespace Speyer
open Module
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Column projections of the bigraded sum in depth h-p-q. -/
structure Bigrading (H : Lefschetz V) (T : Operators H) (h : ℕ) where
  K : ℤ → ℤ → Submodule ℝ V
  depth : ∀ p q, K p q ≤ H.D (h-p-q)
  support : ∀ p q, q < 0 ∨ (h : ℤ) < q → K p q = ⊥
  col : ℤ → End ℝ V
  project : ∀ p q, ∀ x ∈ H.D (h-p-q), col p x ∈ K p q
  fixed : ∀ p q, ∀ x ∈ K p q, col p x = x
  comm : ∀ p x, T.d (col p x) = col p (T.d x)
  differential : ∀ p q, ∀ x ∈ K p q, T.d x ∈ K p (q+1)

namespace Bigrading
variable {H H' : Lefschetz V} {T : Operators H} {U : Operators H'} {h : ℕ}
    (G : Bigrading H T h) (J : Bigrading H' U h)

def cycles (p q : ℤ) := G.K p q ⊓ LinearMap.ker T.d
def boundaries (p q : ℤ) := (G.K p (q-1)).map T.d

lemma sub (p q : ℤ) : G.boundaries p q ≤ G.cycles p q := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨by simpa using G.differential _ _ _ hx,T.dd_apply x⟩

/-- Riesz realization of the degree pairing with the opposite signs. -/
structure Reversed : Prop where
  pairing : ∃ f : End ℝ V,
    Function.Injective f ∧ (∀ p q, (J.K (h-p) (h-q)).map f = G.K p q) ∧
    ∀ x y, inner ℝ (T.d x) (f y) = inner ℝ x (f (U.d y))

variable [FiniteDimensional ℝ V]

lemma low {p q : ℤ} (hl : p + q < h) : G.cycles p q ≤ G.boundaries p q := by
  rintro x ⟨hx,hd⟩
  let n := ((h:ℤ)-p-q-1).toNat
  have he : (h:ℤ)-p-q = (n:ℤ)+1 := by unfold n; omega
  have hg := G.depth _ _ hx
  rw [he] at hg
  obtain ⟨z,hz,h⟩ := T.exact_negative hg hd
  refine ⟨G.col p z,G.project _ _ _ ?_,?_⟩
  · convert hz using 2; omega
  · rw [G.comm,h,G.fixed _ _ _ hx]

lemma high (rev : G.Reversed J) {p q : ℤ} (hh : (h:ℤ) < p+q) :
    G.cycles p q ≤ G.boundaries p q := by
  obtain ⟨f,hinj,hf,ht⟩ := rev.pairing
  intro x hx
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.exists_add_mem_mem_orthogonal (K := G.boundaries p q) x
  subst x
  have hc : v ∈ G.cycles p q := by simpa using (G.cycles p q).sub_mem hx (G.sub _ _ hu)
  have hk : v ∈ G.K p q := hc.1
  rw [← hf] at hk
  obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hk
  have hdy : f (U.d y) ∈ G.K p (q-1) := by
    rw [← hf]
    exact ⟨_,by rw [show (h:ℤ)-(q-1) = h-q+1 by omega]; exact J.differential _ _ _ hy,rfl⟩
  have he := (Submodule.mem_orthogonal _ _).mp hv (T.d (f (U.d y))) ⟨_,hdy,rfl⟩
  rw [ht,inner_self_eq_zero] at he
  -- The degree pairing is nondegenerate on complementary pieces.
  have hk : U.d y = 0 := by
    exact hinj (he.trans (map_zero f).symm)
  obtain ⟨z,_,hz⟩ := J.low (p := h-p) (q := h-q) (by omega)
    (show y ∈ J.cycles _ _ from ⟨hy,hk⟩)
  have hd : T.d (f y) = 0 := hc.2
  have hi := ht (f y) z
  rw [hz,hd,inner_zero_left,eq_comm,inner_self_eq_zero] at hi
  rwa [hi,add_zero]

def betti (p q : ℤ) : ℕ := finrank ℝ (G.cycles p q) - finrank ℝ (G.boundaries p q)
def incoming (p q : ℤ) := finrank ℝ (G.boundaries p q)

theorem concentration (rev : G.Reversed J) {p q : ℤ} (he : p+q ≠ h) : G.betti p q = 0 := by
  refine Nat.sub_eq_zero_of_le (Submodule.finrank_mono ?_)
  rcases he.lt_or_gt with hl|hh
  · exact G.low hl
  · exact G.high J rev hh

theorem dimension (p q : ℤ) :
    finrank ℝ (G.K p q) = G.incoming p q + G.incoming p (q+1) + G.betti p q := by
  have hh := (T.d.domRestrict (G.K p q)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype] at hh
  have := Submodule.finrank_mono (G.sub p q)
  unfold incoming betti
  unfold cycles at *
  unfold boundaries at *
  rw [add_sub_cancel_right]
  omega

lemma bottom (p : ℤ) : G.incoming p 0 = 0 := by
  simp [incoming,boundaries,G.support p (-1) (by omega)]

lemma top (p : ℤ) : G.incoming p (h+1) = 0 := by
  have hh := Submodule.finrank_mono ((G.sub p (h+1)).trans
    (inf_le_left : G.cycles p (h+1) ≤ G.K p (h+1)))
  rw [G.support _ _ (by omega)] at hh
  simpa [incoming] using hh

def relations (p q : ℤ) := (G.boundaries p q).comap (G.cycles p q).subtype

theorem betti_eq_finrank (p q : ℤ) :
    G.betti p q = finrank ℝ (G.cycles p q ⧸ G.relations p q) := by
  have he := (G.relations p q).finrank_quotient_add_finrank
  have hb : finrank ℝ (G.relations p q) = finrank ℝ (G.boundaries p q) := by
    rw [← Submodule.finrank_map_subtype_eq,relations,Submodule.map_comap_subtype,
      inf_eq_right.mpr (G.sub p q)]
  rw [hb] at he
  unfold betti
  omega

end Bigrading
end Speyer
