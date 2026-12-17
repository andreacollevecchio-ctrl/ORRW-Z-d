import BrownianFirstExtraction
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
variable {U : Finset (Cell d)}

/-- Cross the level of the minimum distance to all flags at once. Radial
projection onto the sphere about a single flag could enter another ball. -/
theorem flag_crossing_tangent {F : Finset U} {x y c : Cell d} {l D b : ℝ}
    (near : x ∈ flagNeighbourhood F (16*l)) (far : y ∉ flagNeighbourhood F (16*l))
    (hx : dist x c ≤ D) (hy : dist y c ≤ D) (step : dist x y ≤ b) :
    ∃ w : Cell d, dist w c ≤ D ∧ dist x w ≤ b ∧
      Metric.infDist w ((F.image Subtype.val : Finset (Cell d)) : Set (Cell d)) = 16*l ∧
      (∃ j ∈ F, dist w j.val = 16*l) ∧ ∀ j ∈ F, 16*l ≤ dist w j.val := by
  let A : Set (Cell d) := (F.image Subtype.val : Finset (Cell d))
  obtain ⟨u,hu,hit⟩ := near
  have p : u.val ∈ A := Finset.mem_image_of_mem _ hu
  have cx : Metric.infDist x A ≤ 16*l := (Metric.infDist_le_dist_of_mem p).trans hit
  have cy : 16*l ≤ Metric.infDist y A := by
    have cp : IsCompact A := (Finset.finite_toSet _).isCompact
    obtain ⟨v,hv,eq⟩ := cp.exists_infDist_eq_dist ⟨u.val,p⟩ y
    rw [eq]
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    exact (lt_of_not_ge (fun h => far ⟨j,hj,h⟩)).le
  have bp : 0 ≤ b := dist_nonneg.trans step
  have conn := ((convex_closedBall c D).inter (convex_closedBall x b)).isPreconnected
  have cross := conn.intermediate_value (a:=x) (b:=y)
    ⟨Metric.mem_closedBall.mpr hx, Metric.mem_closedBall_self bp⟩
    ⟨Metric.mem_closedBall.mpr hy, Metric.mem_closedBall.mpr ((dist_comm _ _).le.trans step)⟩
    (Metric.continuous_infDist_pt A).continuousOn
  obtain ⟨w,⟨loc,close⟩,level⟩ := cross (show 16*l ∈ Set.Icc _ _ from ⟨cx,cy⟩)
  exact ⟨w,Metric.mem_closedBall.mp loc,(dist_comm _ _).le.trans (Metric.mem_closedBall.mp close),
    level,tangent_of_infDist F ⟨u,hu⟩ w level⟩

/-- The exact boundary point is still inside the 1.6R ball.
The grid hit itself can be inside the thickening by up to εℓ. -/
theorem coarseFirstGrid_tangent {R l n : ℕ} {c : Cell d} {F : Finset U} {ε : ℝ}
    {x : Fin (n+1) → Cell d} (hx : x ∈ coarseFirstGrid c R l F ε n) :
    ∃ w : Cell d, dist w c ≤ 1.6*R ∧ dist (x (Fin.last n)) w ≤ ε*l ∧
      Metric.infDist w ((F.image Subtype.val : Finset (Cell d)) : Set (Cell d)) = 16*l ∧
      (∃ j ∈ F, dist w j.val = 16*l) ∧ ∀ j ∈ F, 16*l ≤ dist w j.val := by
  have pos : coarseHold R < n := hx.1.1
  let i : Fin n := ⟨n-1,by omega⟩
  have eq : i.succ = Fin.last n := Fin.ext (by simp only [i,Fin.val_succ,Fin.val_last]; omega)
  obtain ⟨out,step⟩ := hx.2.2.2.2.1 i
  rw [eq] at step
  exact flag_crossing_tangent hx.2.2.2.2.2 out (hx.2.2.2.1 _) (hx.2.2.2.1 _) step
end ORRW.Theorem11.Coupling
