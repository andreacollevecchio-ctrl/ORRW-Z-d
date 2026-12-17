import GlobalSpliceRetry

/-! # Large splice stages from ordinary fresh windows and the previous Green bound -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization
universe uI uL
variable {d : ℕ} {I : Type uI} {L : Type uL}
local notation "Row" => Rows I L

/-- On every complete window at least 7/10 of the observed prefixes have
small full-trace potential. The window scale always uses the original horizon. -/
def spliceWordGood (T : Table (Cell d) I L) (i : I) (m : ℕ) (K : ℝ) (p : List Row) :=
  ∀ b, b+freshH m ≤ p.length → (7:ℝ)/10 * freshH m ≤
    rc (fun t => spliceReady T i m K (p.take t)) b (freshH m)

private theorem splice_good_take (T : Table (Cell d) I L) (i : I) (m : ℕ) (K : ℝ)
    (p : List Row) (j : ℕ) (good : spliceWordGood T i m K p) :
    spliceWordGood T i m K (p.take j) := by
  intro b fit
  simp only [List.length_take] at fit
  apply (good b (fit.trans (Nat.min_le_right ..))).trans
  exact_mod_cast rc_mono_pred _ _ b (freshH m) (fun t _ ht yes => by
    simpa only [List.take_take,Nat.min_eq_left (ht.le.trans (fit.trans (Nat.min_le_left ..)))] using yes)

private theorem pair_windows (T : Table (Cell d) I L) (i : I) (m : ℕ) (K : ℝ)
    (p : List Row) {j : ℕ} (v : Fin j → Row) (positive : 0 < freshH m)
    (main : spliceWordGood T i m K (p++List.ofFn v))
    (fresh : spliceWordGood T (run T (0,i,∅) p).2.1 m K (List.ofFn v)) :
    v ∈ globalSpliceWindows T i m K p j := by
  intro b fit
  let con := fun t => spliceReady T i m K (p++(List.ofFn v).take t)
  let ref := fun t => spliceReady T (run T (0,i,∅) p).2.1 m K ((List.ofFn v).take t)
  have a := main (p.length+b) (by simp; omega)
  have eqn : rc (fun t => spliceReady T i m K ((p++List.ofFn v).take t)) (p.length+b) (freshH m) =
      rc con b (freshH m) := by
    unfold rc
    apply Finset.sum_congr rfl
    intro k _
    simp [con,Nat.add_assoc,List.take_append_eq_append_take, List.take_of_length_le (Nat.le_add_right p.length (b+k))]
  rw [eqn] at a
  have c := fresh b (by simpa using fit)
  exact common_ready_exists con ref b _ positive ((mul_le_mul_of_nonneg_right (by norm_num : (13:ℝ)/20 ≤ 7/10) (Nat.cast_nonneg _)).trans a) c

section Bounds
variable [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]

private theorem section_real_le {X Y : Type*} [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (P : Measure X) (Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (D : Set (X × Y)) (z : ℝ) (hz : 0 ≤ z) (cap : ∀ x, Q.real (Prod.mk x ⁻¹' D) ≤ z) :
    (P.prod Q).real D ≤ z := by
  have h : (P.prod Q) D ≤ ENNReal.ofReal z := by
    rw [Measure.prod_apply (Set.to_countable _).measurableSet]
    calc
      _ ≤ ∫⁻ _ : X, ENNReal.ofReal z ∂P := lintegral_mono fun x => by
        simpa only [ofReal_measureReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal (cap x)
      _ = _ := by simp
  simpa only [measureReal_def,ENNReal.toReal_ofReal hz] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h

/-- Average the joint good-window bound over the actual observed prefix. The
exceptional windows of the original path are charged under their unconditional
law. The fresh restart needs only a prefix of a full fresh word. -/
theorem spliceStage_of_word_windows {F : Type*} {T : Table (Cell d) I L} (G : Geometry F T)
    (noLoop : ∀ i l, T i l ≠ some (0,i))
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l=none})
    (step : ∀ r z, ‖(tick T r z).1-z.1‖ ≤ G.step) :
    ∀ᶠ m : ℕ in atTop, ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 2⁻¹ ≤ a → ∀ K C : ℝ, 0 ≤ C →
      2*(1-a.toReal)*C*(3*(1+G.step)^2)^G.height*(2*K+4) ≤ 0.0005 →
      GreenBound T a ha C (m-1) →
      (∀ i, (words (tickLaw I L a ha) m).real {w | ¬spliceWordGood T i m K (List.ofFn w)} ≤ (m:ℝ)^(-1000:ℝ)) →
      SpliceStage T (tickLaw I L a ha) m := by
  filter_upwards [global_splice_on_windows G noLoop holdHalf step,eventually_ge_atTop 2] with m retry big
  intro a ha weak K C C0 small green fresh i k km _
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le km
  let m := k+j
  let ν := tickLaw I L a ha
  let P := words ν k
  let Q := words ν j
  let D := BadCut T i k j
  let mainBad : Set ((Fin k → Row) × (Fin j → Row)) :=
    {z | ¬spliceWordGood T i m K (List.ofFn z.1++List.ofFn z.2)}
  have main : (P.prod Q).real mainBad ≤ (m:ℝ)^(-1000:ℝ) := by
    rw [← eventAppend ν k j (fun p => ¬ spliceWordGood T i m K p)]
    exact fresh i
  have one : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by dsimp [m]; omega)
  have pos : 0 < freshH m := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by linarith) _)
  have fiber (u : Fin k → Row) :
      Q.real (Prod.mk u ⁻¹' (D \ mainBad)) ≤ (m:ℝ)^(-1000:ℝ)+(m:ℝ)^(-450:ℝ) := by
    let p := List.ofFn u
    let s := run T (0,i,∅) p
    let E := {v : Fin j → Row | ¬spliceWordGood T s.2.1 m K (List.ofFn v)}
    let J := globalSpliceWindows T i m K p j ∩ {v | ∃ t ≤ j,
      (m:ℝ)^(0.05:ℝ) < ‖recordedOffset T s (List.ofFn v) t‖}
    have jm : j ≤ m := Nat.le_add_left .. 
    have freshBad : Q.real E ≤ (m:ℝ)^(-1000:ℝ) := by
      let f := proposalPrefix (A := Row) j jm
      have mp : MeasurePreserving f (words ν m) Q := selectRows ν ⟨Fin.castLE jm, Fin.castLE_injective jm⟩
      have mass := congrArg ENNReal.toReal (mp.measure_preimage (Set.to_countable E).measurableSet.nullMeasurableSet)
      change (words ν m).real (f ⁻¹' E)= Q.real E at mass
      rw [← mass]
      apply le_trans _ (fresh s.2.1)
      apply real_mono' (words ν m)
      intro v bad good
      apply bad
      change spliceWordGood T s.2.1 m K (List.ofFn (proposalPrefix j jm v))
      rw [prefixList]
      exact splice_good_take T s.2.1 m K _ j good
    have joint := retry a ha weak K C C0 small green i p j jm
    have sub : Prod.mk u ⁻¹' (D \ mainBad) ⊆ E ∪ J := by
      rintro v ⟨bad, mainOk⟩
      by_cases obsolete : v ∈ E
      · exact Or.inl obsolete
      apply Or.inr
      refine ⟨pair_windows T i m K p v pos (Classical.not_not.mp mainOk) (Classical.not_not.mp obsolete),?_⟩
      change ¬ ∀ t ≤ (List.ofFn v).length, ‖recordedOffset T s (List.ofFn v) t‖ ≤ (m:ℝ)^(0.06:ℝ) at bad
      push_neg at bad
      obtain ⟨t,ht,excess⟩ := bad
      exact ⟨t,by simpa using ht,(Real.rpow_le_rpow_of_exponent_le one (by norm_num : (0.05:ℝ)≤0.06)).trans_lt excess⟩
    exact (measureReal_mono sub).trans ((real_union_le' Q E J).trans (add_le_add freshBad joint))
  have rest := section_real_le P Q _ _ (by positivity) fiber
  have incl : D ⊆ mainBad ∪ (D \ mainBad) := fun z hz => by by_cases h : z ∈ mainBad <;> simp [h,hz]
  rw [← badCutLaw]
  have sum := (measureReal_mono (μ := P.prod Q) incl).trans (real_union_le' (P.prod Q) _ _)
  have shrink := Real.rpow_le_rpow_of_exponent_le one (by norm_num : (-1000:ℝ) ≤ -300)
  have arith := tail_sum_le big
  change (P.prod Q).real D ≤ 1/(m:ℝ)^200
  change (m:ℝ)^(-450:ℝ)+(m:ℝ)^(-1000:ℝ)+(m:ℝ)^(-300:ℝ) ≤ 1/(m:ℝ)^200 at arith
  linarith

omit [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L] in
private theorem spliceReady_take (T : Table (Cell d) I L) (i : I) (m : ℕ) (K : ℝ)
    (p : List Row) (t : ℕ) (fit : t ≤ p.length) :
    spliceReady T i m K (p.take t) ↔ ReadyAt (pos T i p) K m t := by
  have tr : traceSet (pos T i (p.take t)) t = traceSet (pos T i p) t := by
    classical
    unfold traceSet
    ext z
    simp only [Finset.mem_image,Finset.mem_range]
    constructor <;> rintro ⟨u,hu,e⟩ <;> refine ⟨u,hu,?_⟩
    · rwa [pos_take T i p u t (by omega)] at e
    · rwa [pos_take T i p u t (by omega)]
  simp only [spliceReady, ReadyAt, List.length_take, min_eq_left fit,tr,pos_take T i p t t le_rfl]


open ORRW.ControllerWindowPredicates

/-- The splice stage from the smaller Green horizon and the controller tests
at scale freshB m. Its threshold is uniform in a, C, centre and starting type. -/
theorem spliceStage_of_child_policies {F : Type*} {T : Table (Cell d) I L} (G : Geometry F T)
    (e : Cell d ≃L[ℝ] Cell d) (lat : TableInLattice T e) (hd : 1 ≤ d)
    (noLoop : ∀ i l, T i l ≠ some (0,i))
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l=none})
    (step : ∀ r z, ‖(tick T r z).1-z.1‖ ≤ G.step) (K Cv : ℝ) (hK : 0 ≤ K) (hCv : 0 < Cv) :
    ∀ᶠ m : ℕ in atTop, ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 2⁻¹ ≤ a → ∀ C : ℝ, 0 ≤ C →
      2*(1-a.toReal)*C*(3*(1+G.step)^2)^G.height*(2*K+4) ≤ 0.0005 →
      GreenBound T a ha C (m-1) →
      ∀ Cf : Cell d → Conc (Cell d), (∀ u,(Cf u).S.u=u) → (∀ u,(Cf u).S.R=(freshB m:ℝ)) →
      (∀ u,(Cf u).S.h=freshh (freshB m)) → (∀ u,(Cf u).rho=1/100) →
      (∀ u,(Cf u).K+1≤K) → (∀ u,(3/4:ℝ)≤(Cf u).S.p) →
      (∀ u,(Cf u).M=visitCap Cv (freshB m)) →
      (∀ i u, u ∈ reachableCentres T i m → FreshChildEstimate T i (tickLaw I L a ha) m u (Cf u) (Pstar d)) →
      SpliceStage T (tickLaw I L a ha) m := by
  classical
  have J0 := G.step_nonneg
  let P := 2*(1000+(d:ℝ))+1
  let Ccov := latticeCoverConstant e G.step
  have cc : 0 ≤ Ccov := by unfold Ccov latticeCoverConstant; positivity
  obtain ⟨room,room'⟩ := fresh_exponent_room hd
  filter_upwards [spliceStage_of_word_windows G noLoop holdHalf step,
    fresh_premise_of_child_policies e lat G.step G.step_nonneg step Cv (Pstar d) P hCv room',
    fresh_union_cost d Ccov P cc room, fresh_tiling_scale, fresh_potential_log K hK,
    eventually_ge_atTop 1600] with m stage cover unionCost tile far big
  intro a ha weak C C0 small gr Cf hu hR hh hρ hKc hp hM policy
  apply stage a ha weak K C C0 small gr
  intro i
  let ν := tickLaw I L a ha
  let μ := words ν m
  let Bad := freshCentreBad T i K m
  obtain ⟨U,card,sites,each⟩ := cover ν i K Cf hu hR hh hρ hKc hp hM (policy i)
  have fb : 0 < freshB m := by
    have r : 0 < Real.sqrt (m:ℝ)/40 := by positivity
    exact_mod_cast r.trans_le (freshB_ge big)
  have fh : 0 < freshh (freshB m) := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast fb) _)
  have sub : {w : Fin m → Row | ¬spliceWordGood T i m K (List.ofFn w)} ⊆ ⋃ u ∈ U, Bad u := by
    intro w fail
    by_contra ok
    apply fail
    intro b fit
    have tests : ∀ u ∈ (U : Set (Cell d)), OrdinaryTest (RelaxedAt (pos T i (List.ofFn w)) K (freshB m))
        (fun t => pos T i (List.ofFn w) t ∈ Metric.ball u (freshB m:ℝ)) (m+1) (freshh (freshB m)) (3/4) := by
      intro u mem s hit hs
      have good : w ∉ Bad u := fun f => ok (Set.mem_iUnion₂.mpr ⟨u,mem,f⟩)
      exact (Classical.not_not.mp good) s (le_of_lt (by simpa [Metric.mem_ball,dist_eq_norm] using hit)) hs
    have fit' : b+freshH m ≤ m := by simpa using fit
    have ready := fresh_window_ready (pos T i (List.ofFn w)) U K m (freshB m) (freshh (freshB m)) (freshH m) (m+1) fb fh tile le_rfl far (sites w)
      tests b (by omega)
    apply ready.trans
    exact_mod_cast rc_mono_pred _ _ b (freshH m) (fun t _ ht yes =>
      (spliceReady_take T i m K (List.ofFn w) t (by simp; omega)).mpr yes)
  apply (real_mono' μ sub).trans
  exact (fresh_window_failure μ U Bad _ each).trans
    ((mul_le_mul_of_nonneg_right card (by positivity)).trans unionCost)

end Bounds
#print axioms spliceStage_of_word_windows
#print axioms spliceStage_of_child_policies
end ORRW.Theorem11.Coupling
