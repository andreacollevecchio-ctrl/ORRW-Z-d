import TangentTraceBound
open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open ORRW.ParentWindowVisitBound
namespace OuterEntrance

variable {d : ℕ}

/-- Covering multiplier for a coarse region of radius at most 4Qℓ. -/
noncomputable def coarseMassCost (d Q : ℕ) (K : ℝ) : ℝ :=
  (1+8*(Q:ℝ))^d * ballCost d K

theorem coarseMassCost_nonneg (d Q : ℕ) {K : ℝ} (hk : 0 ≤ K) :
    0 ≤ coarseMassCost d Q K := by
  unfold coarseMassCost ballCost
  positivity

/-- The bound applies to the entire historical set, even before the
observed start. The packing is deterministic given the set of seen cells.
The number of balls depends on the fixed mesh but not on R. -/
theorem coarse_trace_mass {Y : ℕ → Cell d} {D : Set (Cell d)} {z : Cell d}
    {n stop h Q : ℕ} {r K v : ℝ} (hr : 1 ≤ r) (hk : 0 ≤ K) (hv : 1 ≤ v)
    (hw : (h:ℝ) ≤ r) (hn : n < stop) (ball : ∀ y ∈ D, dist y z ≤ 4*Q*r)
    (tiles : TraceTiles Y D stop h r (K*v))
    (A : Finset (Cell d)) (seen : ∀ y ∈ A, ∃ j ≤ n, Y j = y)
    (inside : ∀ y ∈ A, y ∈ D) :
    (A.card:ℝ) ≤ coarseMassCost d Q K * r^2 * v := by
  have rp := zero_lt_one.trans_le hr
  have vp := zero_lt_one.trans_le hv
  obtain ⟨S,sub,sep,net⟩ :=
    ORRW.ControllerTriggers.exists_separated_net (fun x : Cell d => x) rp A
  have sc := packing_count S z (4*Q*r) r rp (by positivity)
    (fun _ hx _ hy ne => sep (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy) ne)
    (fun x hx => ball _ (inside x (sub hx)))
  rw [show 1+2*(4*Q*r)/r = 1+8*(Q:ℝ) by field_simp; ring] at sc
  let part := fun s => A.filter (fun u => dist u s < r)
  have each (s) (_ : s ∈ S) : ((part s).card:ℝ) ≤ ballCost d K*r^2*v := by
    let D' := {u | u ∈ D ∧ dist u s < r}
    have localTiles : TraceTiles Y D' stop h r (K*v) := fun j hj mem => tiles j hj mem.1
    exact trace_ball_mass hr hk hv hw hn (z:=s)
      (fun _ hy => hy.2.le.trans (by linarith only [rp])) localTiles (part s)
      (fun u hu => seen u (Finset.mem_filter.mp hu).1) (fun u hu =>
        ⟨inside u (Finset.mem_filter.mp hu).1,(Finset.mem_filter.mp hu).2⟩)
  have cover : A ⊆ S.biUnion part := fun y hy => by
    obtain ⟨s,hs,near⟩ := net y hy
    exact Finset.mem_biUnion.mpr ⟨s,hs,Finset.mem_filter.mpr ⟨hy,near⟩⟩
  have sum : (A.card:ℝ) ≤ ∑ s ∈ S, ((part s).card:ℝ) := by
    exact_mod_cast (Finset.card_le_card cover).trans Finset.card_biUnion_le
  have bound := sum.trans (Finset.sum_le_card_nsmul _ _ _ each)
  rw [nsmul_eq_mul] at bound
  have nonneg : 0 ≤ ballCost d K*r^2*v := by unfold ballCost; positivity
  exact (bound.trans (mul_le_mul_of_nonneg_right sc nonneg)).trans_eq
    (by unfold coarseMassCost; ring)

theorem coarse_trace_potential {Y : ℕ → Cell d} {D : Set (Cell d)} {z : Cell d}
    {n stop h Q : ℕ} {r K v : ℝ} (hr : 1 ≤ r) (hk : 0 ≤ K) (hv : 1 ≤ v)
    (hw : (h:ℝ) ≤ r) (hn : n < stop) (ball : ∀ y ∈ D, dist y z ≤ 4*Q*r)
    (tiles : TraceTiles Y D stop h r (K*v))
    (A : Finset (Cell d)) (seen : ∀ y ∈ A, ∃ j ≤ n, Y j = y)
    (inside : ∀ y ∈ A, y ∈ D) (good : TraceSmall Y r (K*v) n) :
    potentialAt A (Y n) ≤ (K + 40000*coarseMassCost d Q K)*v := by
  have rp := zero_lt_one.trans_le hr
  have mass := coarse_trace_mass hr hk hv hw hn ball tiles A seen inside
  refine (restricted_potential_at_s_tick A (Y n) (b:=r/200) (by positivity)
    (K*v) _ ?_ mass).trans_eq (by field_simp; ring)
  unfold TraceSmall at good
  unfold potentialAt
  simp only [dist_eq_norm, ← inv_pow] at good
  apply le_trans _ good
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro u hu
  obtain ⟨mem,near⟩ := Finset.mem_filter.mp hu
  obtain ⟨j,hj,eq⟩ := seen u mem
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),eq⟩,
    by linarith⟩

end OuterEntrance
end ORRW.Theorem11.Coupling
