import ClockRetryFromController

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal Topology
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization JumpClock
open private ORRW.Theorem11.Coupling.cutoff_for_splices from SpliceGreenInduction
open private ORRW.Theorem11.Coupling.spliceReady_take from GlobalSpliceStages
open private ORRW.Theorem11.Coupling.stateCoordinates ORRW.Theorem11.Coupling.tickInNewCoordinates from PeriodicCovariance

variable {d : ℕ} {I L F : Type*}

/-- The controller's ordinary-window tests on the smaller scale and the preceding
Green estimates give actual clock retry data. One extra tick makes the forcing
block nonempty even for a graph with a single type. -/
theorem clock_retry_of_child_data [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L] {T : Table (Cell d) I L} (G : Geometry F T)
    (e : Cell d ≃L[ℝ] Cell d) (lat : TableInLattice T e) (hd : 1 ≤ d)
    (noLoop : ∀ i l, T i l ≠ some (0,i))
    (halfIdle : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l=none})
    (step : ∀ r z, ‖(tick T r z).1-z.1‖ ≤ G.step)
    (C Cv Kc : ℝ) (C0 : 0≤C) (cv : 0<Cv) (kc : 0≤Kc+1) (R₀ : ℕ) :
    ∃ a₀ : ℝ≥0∞, 2⁻¹≤a₀ ∧ a₀<1 ∧ ∀ a (ha : a≤1), a₀≤a →
      (∀ n, GreenBound T a ha C n) → (∀ R ≥ R₀, ChildData T a ha Cv (Pstar d) Kc R) →
      RetryHypotheses T (tickLaw I L a ha) (G.height+1) := by
  let h := G.height+1
  have height (i) : G.parent^[h] i=G.root := by
    rw [show h=G.height+1 from rfl,Function.iterate_succ_apply,G.reaches]
  let K := Kc+1
  let M := 2*C*(3*(1+G.step)^2)^h*(2*K+4)
  have K0 : 0 ≤ K := kc
  have s0 := G.step_nonneg
  have m0 : 0≤M := by dsimp [M]; positivity
  obtain ⟨c,clt,close⟩ := ORRW.Theorem11.Coupling.cutoff_for_splices 0 M m0
  refine ⟨max 2⁻¹ c,le_max_left ..,max_lt (by norm_num) clt,?_⟩
  intro a ha low green children
  have small := (close a ha ((le_max_right ..).trans low)).2
  have win := readyAt_windows_of_child_estimates e lat hd G.step s0 step K Cv kc cv
  filter_upwards [clock_retries_of_word_windows G h height noLoop halfIdle step,win,
    eventually_freshB_ge R₀,eventually_ge_atTop 4] with m trials ordinary hr big
  apply trials a ha ((le_max_left ..).trans low) K C C0 (by dsimp [M] at small; linarith only [small]) (green _)
  intro o
  apply le_trans _ (ordinary (tickLaw I L a ha) (spliceChildAt_of_childData T a ha Cv Kc m big (children _ hr)) o)
  apply real_mono'
  intro w fail good
  apply fail
  intro b fit
  have bm : b+freshH m ≤ m := by simpa using fit
  apply (good b bm).trans
  exact_mod_cast rc_mono_pred _ _ b (freshH m) (fun t _ ht ready =>
    (ORRW.Theorem11.Coupling.spliceReady_take T o m K (List.ofFn w) t (by simp; omega)).mpr ready)

/-- Jump counts are invariant under any invertible linear change of cell
coordinates, also for arbitrary initial marks and genuine same-cell jumps. -/
theorem jumpCount_in_new_coordinates (T : Table (Cell d) I L) (W : Matrix (Fin d) (Fin d) ℝ)
    (inv : IsUnit W.det) (s : State (Cell d) I) (w : List (Rows I L)) :
    jumpCount (changeCoordinates W T) (ORRW.Theorem11.Coupling.stateCoordinates W s) w =
    jumpCount T s w := by
  let e := matrixCellEquiv W inv
  have same (s z : State (Cell d) I) :
      vertex (ORRW.Theorem11.Coupling.stateCoordinates W s)=vertex (ORRW.Theorem11.Coupling.stateCoordinates W z) ↔
        vertex s=vertex z := by
    change (e s.1,s.2.1)=(e z.1,z.2.1) ↔ (s.1,s.2.1)=(z.1,z.2.1)
    simp [e.injective.eq_iff]
  induction w generalizing s with
  | nil => rfl
  | cons r w ih =>
    by_cases eq : vertex s = vertex (tick T r s) <;>
      simp only [jumpCount,ORRW.Theorem11.Coupling.tickInNewCoordinates T W inv,ih,jump,same,eq,if_true,if_false]

theorem freshCount_in_new_coordinates (T : Table (Cell d) I L) (W : Matrix (Fin d) (Fin d) ℝ)
    (inv : IsUnit W.det) (o : I) (w : List (Rows I L)) :
    freshCount (changeCoordinates W T) o w = freshCount T o w := by
  simpa [freshCount,ORRW.Theorem11.Coupling.stateCoordinates] using
    jumpCount_in_new_coordinates T W inv (0,o,∅) w

/-- On the original graph the root clock satisfies the full second-moment splice
under the normalized Green and child estimates. All labels retain their names. -/
theorem periodic_clock_splice_of_child [Fintype I]
    (Γ : PeriodicGraph (Cell d) I) [NeZero (2*Γ.Δ)] (G : Geometry F Γ.table)
    (lat : LatticeTable Γ.table) (hd : 1≤d)
    (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det)
    (C Cv Kc : ℝ) (C0 : 0≤C) (cv : 0<Cv) (kc : 0≤Kc+1) (R₀ : ℕ) :
    let S := changeCoordinates W Γ.table
    ∃ a₀ : ℝ≥0∞, 2⁻¹≤a₀ ∧ a₀<1 ∧ ∀ a (ha : a≤1), a₀≤a →
      (∀ n, GreenBound S a ha C n) → (∀ R ≥ R₀, ChildData S a ha Cv (Pstar d) Kc R) →
      RetryHypotheses S (tickLaw I (Fin (2*Γ.Δ)) a ha) (G.height+1) ∧
      ∃ D : ℝ, 0≤D ∧ ClockSplice Γ.table (tickLaw I (Fin (2*Γ.Δ)) a ha) G.root D := by
  intro S
  let Gs := geometryInNewCoordinates G W inv
  have nl := noLoop_changeCoordinates Γ.table (fun i l edge => Γ.positiveRate.loopFree i l 0 i edge rfl) W inv
  have hh := holdHalf_changeCoordinates Γ.table W (holdHalf_of_positiveRate Γ.positiveRate)
  obtain ⟨c,half,small,ready⟩ := clock_retry_of_child_data Gs (matrixCellEquiv W inv)
    (tableInLattice_changeCoordinates Γ.table lat W inv) hd nl hh
    (tick_step_of_edge _ _ Gs.step_nonneg Gs.edge) C Cv Kc C0 cv kc R₀
  refine ⟨c,half,small,?_⟩
  intro a ha low green children
  have retry := ready a ha low green children
  have height (i) : Gs.parent^[Gs.height+1] i=Gs.root := by rw [Function.iterate_succ_apply,Gs.reaches]
  obtain ⟨D,D0,sp⟩ := proposalJumpCountSplice S Gs.root Gs.parent Gs.label (Gs.height+1)
    (by omega) Gs.fixes height Gs.hold Gs.parentEdge a ha (half.trans low) retry
  refine ⟨retry,D,D0,?_⟩
  intro i j
  simpa only [ClockSplice,S, freshCount_in_new_coordinates Γ.table W inv] using sp i j

#print axioms clock_retry_of_child_data
#print axioms jumpCount_in_new_coordinates
#print axioms periodic_clock_splice_of_child
end ORRW.Theorem11.Coupling
