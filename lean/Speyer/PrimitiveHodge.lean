import Speyer.Lefschetz

noncomputable section
namespace Speyer.Operators
open Module
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {H : Lefschetz V} (T : Operators H) {n : ℕ} {x : V}

/-- The LP component of the homotopy. With e = a* and c = -b* this
is aa* + a*a = I + bb* + b*b. -/
theorem primitive_identity (hx : x ∈ H.P (n+1)) :
    T.a (T.e x) + T.e (T.a x) = x - T.b (T.c x) - T.c (T.b x) := by
  have hb : T.b x ∈ H.D ((n:ℤ)+1+1) := by
    simpa only [Nat.cast_add,Nat.cast_one] using H.primitive _ (T.cut_d hx).2.1
  have he : T.e x ∈ H.D ((n:ℤ)+1+1) := by
    simpa only [Nat.cast_add,Nat.cast_one] using H.primitive _ (T.cut_δ hx).2.1
  have hd := T.up _ _ he
  have hc := T.across _ _ hb
  rw [add_sub_cancel_right] at hd hc
  have hx' : x ∈ H.D ((n:ℤ)+1) := by simpa using H.primitive _ hx
  have hh := congrArg H.second (T.homotopy_apply x)
  rw [(T.cut_δ hx).1,(T.cut_d hx).1,map_add T.d,map_add T.δ,T.dL_apply,T.δL_apply,
    map_add,map_add,map_add,H.second_L n _ hd,H.second_L n _ hc,H.second_L n _ hx',
    H.first_P _ _ hx] at hh
  change T.b (T.c x) + T.a (T.e x) + (T.e (T.a x) + T.c (T.b x)) = x at hh
  rw [eq_sub_iff_add_eq,eq_sub_iff_add_eq]
  refine Eq.trans ?_ hh
  abel

lemma harmonic_zero (hx : x ∈ H.P (n+1)) (ha : T.a x = 0) (he : T.e x = 0) :
    x = 0 := by
  have hh := T.primitive_identity hx
  rw [he,ha,map_zero,map_zero,add_zero] at hh
  have hc := (T.cut_δ hx).2.2.2 n rfl
  have hb := (T.cut_d hx).2.1
  have hi := congrArg (fun y => inner ℝ y x) hh
  dsimp only at hi
  rw [inner_zero_left,inner_sub_left,inner_sub_left,T.adjoint_b hc hx,
    real_inner_comm x (T.c _), ← neg_eq_iff_eq_neg.mpr (T.adjoint_b hx hb)] at hi
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  linarith [real_inner_self_nonneg (x := x),real_inner_self_nonneg (x := T.c x),
    real_inner_self_nonneg (x := T.b x)]

variable [FiniteDimensional ℝ V]

theorem primitive_exact (hx : x ∈ H.P (n+1)) (ha : T.a x = 0) :
    ∃ z ∈ H.P (n+1+1), T.a z = x := by
  let U := (H.P (n+1+1)).map T.a
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.exists_add_mem_mem_orthogonal (K := U) x
  obtain ⟨z,hz,rfl⟩ := Submodule.mem_map.mp hu
  subst x
  have hp : v ∈ H.P (n+1) := by
    simpa using (H.P _).sub_mem hx ((T.cut_d hz).2.2.2 _ rfl)
  have he := (T.cut_δ hp).2.1
  have ho := (Submodule.mem_orthogonal U v).mp hv (T.a (T.e v)) ⟨_,he,rfl⟩
  rw [T.adjoint_a he hp,inner_self_eq_zero] at ho
  rw [map_add,T.a_square hz,zero_add] at ha
  exact ⟨z,hz,by rw [T.harmonic_zero hp ha ho,add_zero]⟩

/-- Lift a primitive solution using injectivity one level below and the
explicit null-homotopy of L. -/
theorem exact_negative (hx : x ∈ H.D ((n:ℤ)+1)) (hd : T.d x = 0) :
    ∃ z ∈ H.D ((n:ℤ)+2), T.d z = x := by
  obtain ⟨u,hu,v,hv,he⟩ := H.decompose (n+1) x (by simpa)
  subst x
  rw [map_add,T.dL_apply] at hd
  have ha := congrArg H.first hd
  rw [map_add,H.first_L,add_zero,map_zero] at ha
  obtain ⟨z,hz,haz⟩ := T.primitive_exact hu ha
  let y := v - T.b z
  have hy : y ∈ H.D ((n:ℤ)+3) := by
    have hh := H.primitive _ (T.cut_d hz).2.1
    simp only [Nat.cast_add,Nat.cast_one] at hv hh
    exact (H.D _).sub_mem (by convert hv using 2) (by convert hh using 2)
  have hz' : z ∈ H.D ((n:ℤ)+2) := by
    have hh := H.primitive _ hz
    push_cast at hh
    convert hh using 2
  have he : T.d z + H.L y = u + H.L v := by
    rw [(T.cut_d hz).1,haz,show y = v - T.b z from rfl,map_sub]; abel
  have hdy : T.d y = 0 := by
    apply H.injective (n+1)
    · have h := T.up _ _ hy
      push_cast
      convert h using 2; ring
    · have hh := congrArg T.d he
      rw [map_add,T.dd_apply,zero_add,T.dL_apply,map_add,T.dL_apply,hd] at hh
      exact hh
  refine ⟨z + T.δ y,(H.D _).add_mem hz' ?_,?_⟩
  · have hh := T.across _ _ hy
    convert hh using 2; ring
  · have hh := T.homotopy_apply y
    rw [hdy,map_zero,add_zero] at hh
    rw [map_add,hh,he]

end Speyer.Operators
