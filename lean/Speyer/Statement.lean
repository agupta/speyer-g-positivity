import Speyer.Mixed
import Speyer.SeriesParallel
import Speyer.TotalFaces

/-! Conditional Speyer statements. All external inputs are visible in
the binders. A uses the diagonal and B uses C. -/
noncomputable section
namespace Speyer
open Polynomial Matroid

variable {α : Type} [Finite α] {g : Matroid α → ℤ[X]} {D : Matroid α → Matroid α → ℤ[X]}

theorem TheoremC (chow : ChowKahlerData α) (bridge : ChamberBridgeData g D)
    (data : SubdivisionData g) (M K : Matroid α)
    (hm : Connected M) (hk : Connected K) (minor : K ≤m M) (size : 2 ≤ K.E.ncard) :
    HasNonnegativeQuotient (g M - g K) (X * (1 + X)) :=
  minorMonotone_of_mixed bridge.toGraphLiftData (mixed_positive chow bridge) data.dual
    M K hm hk minor size

theorem TheoremA (chow : ChowKahlerData α) (bridge : ChamberBridgeData g D)
    (data : SubdivisionData g) (M : Matroid α) :
    HasNonnegativeQuotient (g M) 1 :=
  positive_of_diagonal (mixed_positive chow bridge) bridge.diagonal data.vanishes data.product M

theorem TheoremB (chow : ChowKahlerData α) (bridge : ChamberBridgeData g D)
    (data : SubdivisionData g) {M : Matroid α} {r : ℕ} (s : Subdivision M)
    (uniform : Uniform M r) (hr : 0 < r) (hn : r < M.E.ncard) : FaceBounds s r :=
  s.faceBounds_of_minorMonotone (data.laws bridge.toGraphProjection) (TheoremC chow bridge data) uniform hr hn

theorem total_faces (chow : ChowKahlerData α) (bridge : ChamberBridgeData g D)
    (data : SubdivisionData g) {M : Matroid α} {r i : ℕ} (s : Subdivision M)
    (uniform : Uniform M r) (hi : 1 ≤ i) (hir : i ≤ r) (hn : r < M.E.ncard) :
    (s.looplessCells i).card ≤ (M.E.ncard-i-1).choose (r-i) * (2*M.E.ncard-r-1).choose (i-1) :=
  s.totalFaces uniform (data.laws bridge.toGraphProjection) (TheoremC chow bridge data) hi hir hn

end Speyer
