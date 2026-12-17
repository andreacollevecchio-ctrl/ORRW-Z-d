import OuterRingBudget
open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open ORRW.ParentWindowVisitBound
namespace OuterEntrance

variable {d : ℕ}

/-- Local information on the entire observed trace at one physical tick. -/
def TraceSmall (Y : ℕ → Cell d) (r K : ℝ) (j : ℕ) : Prop :=
  ∑ u ∈ ((Finset.range (j+1)).image Y).filter (fun u => dist u (Y j) < r/100),
    ((1+dist u (Y j))^2)⁻¹ ≤ K

/-- Each historical visit in D with enough time left admits a tile.
Its width may depend on the start. The last tested tick is strictly before stop. -/
def TraceTiles (Y : ℕ → Cell d) (D : Set (Cell d)) (stop h : ℕ) (r K : ℝ) : Prop :=
  ∀ j, j+h ≤ stop → Y j ∈ D →
    ∃ l, 0 < l ∧ l ≤ h ∧ 3*l ≤ 4*rc (TraceSmall Y r K) j l ∧
      ∀ t, j ≤ t → t < j+l → dist (Y t) (Y j) ≤ r/400

noncomputable def ballCost (d : ℕ) (K : ℝ) := (25601:ℝ)^d * (4*K+1)

set_option maxHeartbeats 1300000 in
/-- One separated net for the whole tangent ball. The residual h ticks include
the initial tick if no window has yet finished. -/
theorem trace_ball_mass {Y : ℕ → Cell d} {D : Set (Cell d)} {z : Cell d}
    {n stop h : ℕ} {r K v : ℝ} (hr : 1 ≤ r) (hk : 0 ≤ K) (hv : 1 ≤ v)
    (hw : (h:ℝ) ≤ r) (hn : n < stop) (ball : ∀ y ∈ D, dist y z ≤ 16*r)
    (tiles : TraceTiles Y D stop h r (K*v))
    (A : Finset (Cell d)) (seen : ∀ y ∈ A, ∃ j ≤ n, Y j = y)
    (inside : ∀ y ∈ A, y ∈ D) :
    (A.card:ℝ) ≤ ballCost d K * r^2 * v := by
  have rp := zero_lt_one.trans_le hr
  have vp := zero_lt_one.trans_le hv
  have ep : 0 < r/800 := by positivity
  obtain ⟨S,sub,sep,net⟩ :=
    ORRW.ControllerTriggers.exists_separated_net (fun x : Cell d => x) ep A
  have sc := packing_count S z (16*r) (r/800) ep (by positivity)
    (fun _ hx _ hy ne => sep (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy) ne)
    (fun x hx => ball _ (inside x (sub hx)))
  rw [show 1+2*(16*r)/(r/800) = 25601 by field_simp; ring] at sc
  let part := fun s => A.filter (fun u => dist u s < r/800)
  have each (s) (_ : s ∈ S) : ((part s).card:ℝ) ≤ (4*K+1)*r^2*v := by
    have key := last_visit_ball_count Y n h (fun y => y ∈ D) s (ε:=r/800)
      (H:=r/400) (ρ':=r/100) (Kb:=K*v) ep.le (by positivity) (by positivity)
      (by linarith) (fun j _ hj _ complete => by
        obtain ⟨l,lp,lh,count,move⟩ := tiles j (by omega) hj
        obtain ⟨t,lo,hi,good⟩ := exists_ready_of_rc (p:=3/4) (s:=j)
          (ready:=TraceSmall Y r (K*v)) (by norm_num) lp (by
            have e : (3:ℝ)*l ≤ 4*rc (TraceSmall Y r (K*v)) j l := by exact_mod_cast count
            linarith)
        exact ⟨t,lo,by omega,move t lo hi,good⟩) (part s) (fun u hu => by
          obtain ⟨mem,near⟩ := Finset.mem_filter.mp hu
          obtain ⟨j,hj,eq⟩ := seen u mem
          exact ⟨j,hj,eq,inside u mem,near⟩)
    have sq := pow_le_pow_left₀ (by positivity : 0 ≤ 1+2*(r/800)+r/400)
      (show 1+2*(r/800)+r/400 ≤ 2*r by linarith) 2
    have tail := hw.trans ((show r ≤ r^2 by nlinarith).trans
      (le_mul_of_one_le_right (sq_nonneg _) hv))
    linarith only [key,mul_le_mul_of_nonneg_left sq (show 0 ≤ K*v by positivity),tail]
  have cover : A ⊆ S.biUnion part := by
    intro u hu
    obtain ⟨s,hs,near⟩ := net u hu
    exact Finset.mem_biUnion.mpr ⟨s,hs,Finset.mem_filter.mpr ⟨hu,near⟩⟩
  have sum : (A.card:ℝ) ≤ ∑ s ∈ S, ((part s).card:ℝ) := by
    exact_mod_cast (Finset.card_le_card cover).trans Finset.card_biUnion_le
  have bound := sum.trans (Finset.sum_le_card_nsmul _ _ _ each)
  rw [nsmul_eq_mul] at bound
  exact (bound.trans (mul_le_mul_of_nonneg_right sc (by positivity))).trans_eq
    (by unfold ballCost; ring)

theorem trace_ball_potential {Y : ℕ → Cell d} {D : Set (Cell d)} {z : Cell d}
    {n stop h : ℕ} {r K v : ℝ} (hr : 1 ≤ r) (hk : 0 ≤ K) (hv : 1 ≤ v)
    (hw : (h:ℝ) ≤ r) (hn : n < stop) (ball : ∀ y ∈ D, dist y z ≤ 16*r)
    (tiles : TraceTiles Y D stop h r (K*v))
    (A : Finset (Cell d)) (seen : ∀ y ∈ A, ∃ j ≤ n, Y j = y)
    (inside : ∀ y ∈ A, y ∈ D) (good : TraceSmall Y r (K*v) n) :
    potentialAt A (Y n) ≤ (K + 40000*ballCost d K)*v := by
  have rp := zero_lt_one.trans_le hr
  have mass := trace_ball_mass hr hk hv hw hn ball tiles A seen inside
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
