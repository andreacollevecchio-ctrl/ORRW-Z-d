import PolicyOuterEntranceClock

open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.ControllerWindowPredicates
open ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling ORRW.PolicyRecord
namespace OuterEntrance
variable {d : ℕ} {I L : Type*} [MeasurableSpace L]

theorem comparison_at_fine_clock {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L]
    [Nonempty L] [Fintype F] [MeasurableSpace L] [MeasurableSingletonClass L]
    {T : Table (Cell d) I L} (G : Geometry F T) :
    ∃ m₂ : ℕ, ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 2⁻¹ ≤ a →
      ∀ (cfg : FineData d) (i : I) (N : ℕ) (c : Cell d) (C : Conc (Cell d)) (policy : CoverPolicy T i cfg.sc.R N c C)
        (Jt : ℝ)
        (_hJ : ∀ (r : Rows I L) z, dist (tick T r z).1 z.1 ≤ Jt)
        (_hρ : (cfg.sc.t + cfg.sc.ξ) * (cfg.sc.R : ℝ) + Jt ≤ 4 * (cfg.sc.R : ℝ)), m₂ ≤ cfg.sc.r ^ 2 →
        Splices T (tickLaw I L a ha) (4 * cfg.sc.R ^ 2) →
        (∀ u : Cell d, 0.9 * ‖u‖ ^ 2 ≤
            (horizonForm T (tickLaw I L a ha) G.root (4 * cfg.sc.R ^ 2) u : ℝ) ∧
          (horizonForm T (tickLaw I L a ha) G.root (4 * cfg.sc.R ^ 2) u : ℝ) ≤ 1.1 * ‖u‖ ^ 2) →
        PolicyOffsetRetryWeak T i cfg.sc.R N c C policy (tickLaw I L a ha)
          (clock policy cfg)
          (Metric.closedBall 0 ((cfg.sc.t + cfg.sc.ξ) * cfg.sc.R) ∩ outsideHoles cfg.centres (5 * cfg.sc.r)) cfg.sc.r →
        ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (B : OccupationBrownian d Ξ),
          StoppedOccupationComparison
            (words (tickLaw I L a ha) (N + 1 + (hScale (cfg.sc.R : ℝ) + 1)))
            (fun s w => policyHist cfg.sc.R w s) (policyPath T i cfg.sc.R N c C policy)
            (clock policy cfg)
            (Metric.closedBall 0 ((cfg.sc.t + cfg.sc.ξ) * cfg.sc.R) ∩ outsideHoles cfg.centres (5 * cfg.sc.r)) cfg.sc.r cfg.sc.R B := by
  obtain ⟨m₂, h⟩ := policy_stoppedComparison_of_offsetRetryWeak G
  refine ⟨m₂, ?_⟩
  intro a ha weak cfg i N c C policy Jt hJ hρ hr splice spec retry
  let R := cfg.sc.R
  refine h a ha weak i R N c C policy
    (clock policy cfg)
    (fun v => (clock_le_policyHorizon policy cfg v).trans (policyHorizon_le T i R N c C policy v))
    (Metric.closedBall 0 ((cfg.sc.t + cfg.sc.ξ) * R) ∩ outsideHoles cfg.centres (5 * cfg.sc.r))
    ((cfg.sc.t + cfg.sc.ξ) * (R : ℝ)) Jt ?_ hJ hρ cfg.sc.r hr splice spec retry
  intro y hy
  have h1 := hy.1
  rwa [Metric.mem_closedBall, dist_zero_right] at h1

theorem excursions_of_observable_clock {Ξ : Type*} [MeasurableSpace Ξ]
    (T : Table (Cell d) I L) (i : I) (R N : ℕ) (c : Cell d) (Cv Kc : ℝ)
    (count : ℕ) (lat : Set (Cell d)) (hCv : 0 ≤ Cv) (J : ℕ) (hd4 : 4 ≤ d) :
    let C := policyWindowTests R c Cv Kc count lat
    ∀ (policy : CoverPolicy T i R N c C)
      (μ : Measure (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L)) (B : OccupationBrownian d Ξ)
      (τ : (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℕ)
      (_hd : HistData (fun s w => policyHist R w s) (policyPath T i R N c C policy) τ)
      (_bounded : ∀ w, τ w ≤ policyHorizon T i R N c C policy w)
      (centres : Finset (EuclideanSpace ℝ (Fin d))) (t ξ Lh : ℝ) (r m0 : ℕ),
      centres.card ≤ J → 0 < ξ → ξ ≤ 1 → tubeR0 d t ξ ≤ R →
      HoleParams d J Lh r R m0 (tubeP d t ξ) →
      ((2 * R ^ 2 : ℕ) : ℝ) ^ (0.492 : ℝ) ≤ ξ * R / 8 →
      (∀ S : Set (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L), MeasurableSet S) →
      StoppedOccupationComparison μ (fun s w => policyHist R w s) (policyPath T i R N c C policy)
        τ
        (excRegion centres t ξ r R) r R B →
      ∃ (exc : OccupationTrials μ (fun s w => policyHist R w s) (policyPath T i R N c C policy)
          τ
          (Metric.closedBall 0 ((t + ξ) * R) ∩ outsideHoles centres (5 * r)) r R B (tubeP d t ξ / 2))
        (Nn : (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℕ)
        (visits : ℕ → (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℝ),
        (∀ n w, n < Nn w →
          (R : ℝ) ^ 2 * (∑ j ∈ Finset.range n, exc.score j w) ≤
            (∑ j ∈ Finset.range n, visits j w) + 2 * (R : ℝ) ^ 2) ∧
        (∀ n w, n < Nn w →
          (∑ j ∈ Finset.range n, visits j w) ≤ (R : ℝ) ^ 2 * ((Cv + 1) * Real.log R)) := by
  intro C policy μ B τ hd bounded centres t ξ Lh r m0 hcard hξ hξ1 hR0 hP hε hall hcmp
  have hp := tubeP_pos d t ξ
  have hR2 : 2 ≤ R := by
    have h1 := hP.dr
    have h2 := hP.rR
    omega
  have hhole : HoleMassFirst μ (fun s w => policyHist R w s) (policyPath T i R N c C policy)
      τ
      centres r R (excRegion centres t ξ r R) (excEntry centres t Lh r R) ((t + ξ / 2) * R)
      (tubeP d t ξ / 16) := by
    intro j w hμ hs
    exact (holeMassFirst_of_comparison hall hd B centres t ξ Lh ((t + ξ / 2) * R) r R hξ.le hcmp hd4 J
      hcard hP.Lh500 hP.dr m0 hP.lo hP.hi hP.m0R hP.eps hP.big j w hμ hs).trans hP.hole
  have hbudget : tubeP d t ξ / 2 + 4 * (((2 * R ^ 2 : ℕ) : ℝ) ^ (-6 : ℝ) + tubeP d t ξ / 16) ≤
      tubeP d t ξ := by
    have := hP.tail
    linarith
  let Y := policyPath T i R N c C policy
  let reg := excEntry centres t Lh r R
  let rad := (t + ξ / 2) * R
  let exc := excursionTrialsFirst μ (fun s w => policyHist R w s) Y τ B centres t ξ Lh
    (tubeP d t ξ / 2) r R hd (by omega) hP.rR hξ hξ1 (by linarith [hP.Lh500])
    (by linarith [tubeP_le_one d t ξ]) hε (tubeP d t ξ) (tubeP d t ξ / 16)
    (tubeMass_uniform (by omega) hξ B hR0) hhole hbudget
  refine ⟨exc, excCount reg rad Y τ, fun j w => (excVisits reg rad Y τ R j w : ℝ),
    fun n w hn => excPaid reg rad Y τ R n w hn, ?_⟩
  apply excParentCap
  intro w
  have cap : occBall Y τ R w ≤ C.M + 1 :=
    (card_filter_mono _ (Finset.range_subset.2 (bounded w))).trans
      (policy_occBall_le T i R N c C policy rfl rfl w)
  exact (show (occBall Y τ R w : ℝ) ≤ (C.M:ℝ)+1 by exact_mod_cast cap).trans
    (policyWindowTests_excursion_cap R c Cv Kc count lat hCv hR2)

theorem excursions_at_fine_clock {Ξ : Type*} [MeasurableSpace Ξ]
    (F : FineData d) (T : Table (Cell d) I L) (i : I) (N : ℕ) (c : Cell d) (Cv Kc : ℝ)
    (count : ℕ) (lat : Set (Cell d)) (hCv : 0 ≤ Cv) (J : ℕ) (hd4 : 4 ≤ d) :
    let R := F.sc.R
    let C := policyWindowTests R c Cv Kc count lat
    ∀ (policy : CoverPolicy T i R N c C)
      (μ : Measure (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L)) (B : OccupationBrownian d Ξ)
      (m0 : ℕ), 
      F.centres.card ≤ J → 0 < F.sc.ξ → F.sc.ξ ≤ 1 → tubeR0 d F.sc.t F.sc.ξ ≤ R →
      HoleParams d J F.sc.L F.sc.r R m0 (tubeP d F.sc.t F.sc.ξ) →
      ((2 * R ^ 2 : ℕ) : ℝ) ^ (0.492 : ℝ) ≤ F.sc.ξ * R / 8 →
      (∀ S : Set (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L), MeasurableSet S) →
      StoppedOccupationComparison μ (fun s w => policyHist R w s) (policyPath T i R N c C policy)
        (clock policy F)
        (excRegion F.centres F.sc.t F.sc.ξ F.sc.r R) F.sc.r R B →
      ∃ (exc : OccupationTrials μ (fun s w => policyHist R w s) (policyPath T i R N c C policy)
          (clock policy F)
          (Metric.closedBall 0 ((F.sc.t + F.sc.ξ) * R) ∩ outsideHoles F.centres (5 * F.sc.r)) F.sc.r R B (tubeP d F.sc.t F.sc.ξ / 2))
        (Nn : (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℕ)
        (visits : ℕ → (Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L) → ℝ),
        (∀ n w, n < Nn w →
          (R : ℝ) ^ 2 * (∑ j ∈ Finset.range n, exc.score j w) ≤
            (∑ j ∈ Finset.range n, visits j w) + 2 * (R : ℝ) ^ 2) ∧
        (∀ n w, n < Nn w →
          (∑ j ∈ Finset.range n, visits j w) ≤ (R : ℝ) ^ 2 * ((Cv + 1) * Real.log R)) := by
  intro R C policy μ B m0
  exact excursions_of_observable_clock T i R N c Cv Kc count lat hCv J hd4 policy μ B
    (clock policy F) (histData policy F) (clock_le_policyHorizon policy F)
    F.centres F.sc.t F.sc.ξ F.sc.L F.sc.r m0

omit [MeasurableSpace L]
variable {T : Table (Cell d) I L} {i : I} {R N : ℕ} {c : Cell d} {C : Conc (Cell d)}
variable (P : CoverPolicy T i R N c C) (F : FineData d)
local notation "Word" => Fin (N + 1 + (hScale (R : ℝ) + 1)) → Rows I L

/-- Trace an actual entrance used by the occupation trials. Its comparison endpoint
is observable; every live entrance is already in the narrow comparison region. -/
theorem excursion_entrance (j m : ℕ) (margin : ℝ) (hmargin : 0 ≤ margin) (hL : 5 ≤ F.sc.L) :
    let Y := policyPath T i R N c C P
    let entry := excEntry F.centres F.sc.t F.sc.L F.sc.r F.sc.R
    let reg := excRegion F.centres F.sc.t margin F.sc.r F.sc.R
    let σ := excStart entry ((F.sc.t+F.sc.ξ/2)*F.sc.R) Y (clock P F) j
    occupationStop (fun s w => policyHist R w s) σ ∧
    occupationStop (fun s w => policyHist R w s) (regionalEnd P F σ m reg) ∧
    ∀ w, σ w < clock P F w → Y w (σ w) ∈ reg := by
  intro Y entry reg σ
  have hs := excStart_stop entry ((F.sc.t+F.sc.ξ/2)*F.sc.R) Y (clock P F) (histData P F) j
  refine ⟨hs, regionalEnd_stop P F σ hs m reg, ?_⟩
  intro w active
  rcases excStart_spec entry ((F.sc.t+F.sc.ξ/2)*F.sc.R) Y (clock P F) j w with h|h
  · exact excEntry_subset F.centres F.sc.r F.sc.R hmargin hL h.2
  · exact (not_le.mpr active h).elim

/-- A selected annulus/list reaches the physical endpoint precisely when none
of its record tests interrupted earlier. Boundary ties need no exceptional event. -/
theorem terminal_eq_endpoint_iff (w : Word) :
    terminal P F w = endpoint P w ↔
      ∀ k < endpoint P w, ¬ F.interrupted c C (through P w k) := by
  constructor
  · intro e k hk hit
    have := (terminal_le_iff P F w k).2 (.inl ⟨k,le_rfl,hit⟩)
    omega
  · intro clean
    have le := terminal_le_endpoint P F w
    by_contra ne
    have lt : terminal P F w < endpoint P w := by omega
    rcases (terminal_le_iff P F w _).1 le_rfl with ⟨k,hk,hit⟩|late
    · exact clean k (lt_of_le_of_lt hk lt) hit
    · omega

/-- Both reasons for flagging persist when further observed parent states are appended. -/
theorem flagged_append (a b : List (St (Cell d) I)) (x : Cell d) :
    F.flagged a x → F.flagged (a++b) x := by
  unfold FineData.flagged
  have cat : F.childRecord (a++b) x = F.childRecord a x ++ F.childRecord b x := List.filter_append ..
  rw [cat]
  rintro (⟨j,hj,fail,uncapped⟩|spent)
  · left
    refine ⟨j, by simp only [List.length_append]; omega, ?_, ?_⟩
    · rwa [List.take_append_of_le_length hj]
    · intro k hk
      rw [List.take_append_of_le_length (hk.trans hj)]
      exact uncapped k hk
  · right
    rw [List.filter_append, List.length_append]
    omega

theorem flag_persists (w : Word) {k n : ℕ} (hk : k ≤ n) (x : Cell d) :
    F.flagged (through P w k) x → F.flagged (through P w n) x := by
  intro flag
  rw [← through_take P w hk] at flag
  have more := flagged_append F _ ((through P w n).drop (k+1)) x flag
  rwa [List.take_append_drop] at more

/-- On the terminal-list event, the two fine-flag causes are discharged on the entire
earlier history from the final flags. Only the annulus tests and parent cap are checked
at earlier ticks. -/
theorem terminal_of_selected_flags (w : Word)
    (covered : ∀ x, F.tracked c x → F.flagged (through P w (endpoint P w)) x →
      ∃ u ∈ F.centres, dist (x-c) u ≤ (F.sc.r:ℝ)/10)
    (packing : ¬ F.fineTrigger c (through P w (endpoint P w)))
    (annulus : ∀ k < endpoint P w, let recd := through P w k
      ¬ cpConc C recd ∧ ¬ F.bandFailure c recd (4*F.δ) (F.test F.coarse c).S.h ∧
      ¬ F.bandFailure c recd (5*F.sc.ξ) (F.test F.coarse c).S.h' ∧
      ((recd.filter (fun z => F.band c (4*F.δ) z.1)).length:ℝ) ≤
        F.bandConstant*(F.sc.R:ℝ)^2*Real.log F.sc.R) :
    terminal P F w = endpoint P w := by
  apply (terminal_eq_endpoint_iff P F w).2
  intro k hk hit
  obtain ⟨cap,ord,fast,num⟩ := annulus k hk
  rcases hit with h|h|h|h|⟨x,tr,fl,out⟩|⟨S,size,flags,sep⟩
  · exact cap h
  · exact ord h
  · exact fast h
  · exact not_lt.mpr num h
  · obtain ⟨u,hu,le⟩ := covered x tr (flag_persists P F w hk.le x fl)
    exact not_lt.mpr le (out u hu)
  · exact packing ⟨S,size,fun x h => ⟨(flags x h).1,flag_persists P F w hk.le x (flags x h).2⟩,sep⟩

theorem log_at_selected_endpoint (w : Word)
    (clean : ∀ k < endpoint P w, ¬ F.interrupted c C (through P w k))
    (good : w ∉ occBadSet F.sc F.centres (policyPath T i R N c C P) (clock P F)) :
    ¬ occViolated F.sc F.centres (policyPath T i R N c C P w) (endpoint P w) := by
  rw [← (terminal_eq_endpoint_iff P F w).2 clean]
  exact log_at_terminal P F good

/-- The later record convention J.T = depth+1 costs at most one kernel term.
The extra position is arbitrary; no post-terminal transition estimate is needed. -/
theorem one_extra_tick_log (w : Word)
    (clean : ∀ k < endpoint P w, ¬ F.interrupted c C (through P w k))
    (good : w ∉ occBadSet F.sc F.centres (policyPath T i R N c C P) (clock P F))
    (X : ℕ → Cell d) (agrees : ∀ k ≤ endpoint P w, X k = policyPath T i R N c C P w k)
    (z : Cell d) (pole : ‖z‖ ≤ (F.sc.t-F.sc.ξ/2)*F.sc.R)
    (smooth : 0 < F.sc.D^2*(F.sc.r:ℝ)^2) :
    (∑ j ∈ (Finset.range (endpoint P w+2)).filter
      (fun j => ‖X j‖ ≤ F.sc.t*F.sc.R ∧ ∀ u ∈ F.centres, F.sc.L*F.sc.r < dist (X j) u),
      1/(F.sc.D^2*(F.sc.r:ℝ)^2 + dist (X j) z ^ 2)) ≤
      F.sc.Clog * Real.log F.sc.R + 1/(F.sc.D^2*(F.sc.r:ℝ)^2) := by
  have old := logEst_of_not_violated F.sc F.centres _ (endpoint P w)
    (log_at_selected_endpoint P F w clean good) X (endpoint P w) le_rfl agrees z pole
  simp only [Finset.sum_filter] at old ⊢
  rw [Finset.sum_range_succ]
  apply add_le_add old
  split_ifs
  · apply one_div_le_one_div_of_le smooth
    linarith [sq_nonneg (dist (X (endpoint P w+1)) z)]
  · positivity

end OuterEntrance
end ORRW.Theorem11.Coupling
