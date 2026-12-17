import RecordedAnnulusTracking

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization
variable {d : ℕ} {I L : Type*}
local notation "Row" => Rows I L

theorem tracking_until_outer (T : Table (Cell d) I L) (i : I) (x : Cell d)
    (n M base idx : ℕ) (hn : 1≤n) (cap : ℕ → ℕ)
    (W : Matrix (Fin d) (Fin d) ℝ)
    (up : ∀ z, ‖Matrix.toEuclideanLin W z‖ ≤ 2*‖z‖)
    (low : ∀ z, ‖z‖ ≤ 2*‖Matrix.toEuclideanLin W z‖)
    (r : ℝ) (hr : 1≤r) (lower : (greenScale base idx:ℝ) ≤ 32*r^(1.05:ℝ))
    (k m t : ℕ) (mt : m≤annulusTicks n r) (fit : k+m≤M) (w : Fin M → Row) (ht : t≤m)
    (alive : t < firstRecordTick (fun u : ℕ => 2 ≤ stoppedRadius T i W x r k w u)
      (proposalSigma T i x n (greenActive base (greenTopLevel n-base) idx) cap
        (recordedFailure T i x cap) w - k)) :
    let s := recordedState T i (List.ofFn w) k
    ‖Matrix.toEuclideanLin W (s.1 + proposalPath T s.2.1 (proposalSuffix k m fit w) t -
      proposalPath T i w (k+t : ℕ))‖ ≤ 512*r^(0.42:ℝ) := by
  intro s
  let act := greenActive base (greenTopLevel n-base) idx
  let σ := proposalSigma T i x n act cap (recordedFailure T i x cap) w
  have spec := firstRecordTick_spec (fun u : ℕ => 2 ≤ stoppedRadius T i W x r k w u) (σ-k)
  have lim : t < σ-k := alive.trans_le spec.1
  have within (u) (hu : u≤t) : ‖pos T i (List.ofFn w) (k+u)-x‖ ≤ 4*r := by
    have h := lt_of_not_ge (spec.2.1 u (hu.trans_lt alive))
    simp only [stoppedRadius,annulusRadius,← Nat.cast_add,proposalPath_atTick] at h
    have hp := (div_lt_iff₀ (by linarith : 0<r)).mp h
    linarith [low (pos T i (List.ofFn w) (k+u)-x)]
  have sr : ‖s.1-x‖ ≤ 4*r := by simpa [s,recordedState,pos] using within 0 (Nat.zero_le t)
  have rl : r ≤ r^(1.05:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hr (by norm_num : (1:ℝ)≤1.05)
  have big := (annulusScale_bounds r hr).1
  rw [proposalPath_atTick,proposalPath_atTick]
  apply recorded_track_whitened T i x n M act cap (annulusScale r) k m t w W up r 512 fit ht _ (by omega : k+t<σ)
  rcases annulus_scale_choice r hr n hn base idx lower with global | ⟨hb,err⟩
  · exact Or.inl global
  · refine Or.inr ⟨hb,ht.trans (mt.trans (annulusScale_time r hr n)),by linarith,?_,err⟩
    intro u hu
    change ‖pos T i (List.ofFn w) (k+u)-s.1‖ ≤ _
    have tri := norm_sub_le (pos T i (List.ofFn w) (k+u)-x) (s.1-x)
    rw [sub_sub_sub_cancel_right] at tri
    linarith [within u hu]

universe uBM
/-- Apply the actual stopped Brownian comparison on a padded word. The fresh
tracking hypothesis has been discharged on both branches of the scale choice. -/
theorem recorded_annulus_crossing {F : Type*} [Fintype I] [Fintype L] [Nonempty L]
    [Fintype F] [MeasurableSpace L] [MeasurableSingletonClass L]
    {T : Table (Cell d) I L} (G : Geometry F T) (hd : 4≤d) (c : ℝ) (hc : 0<c) :
    ∃ R : ℝ, 1≤R ∧ ∀ r≥R, ∀ (n : ℕ), 1≤n → ∀ (a : ℝ≥0∞) (ha : a≤1), 2⁻¹≤a →
      Splices T (tickLaw I L a ha) n →
      let m := annulusTicks n r
      let ν := tickLaw I L a ha
      let Q := horizonMatrix T ν G.root n
      let J := Fin n → Row
      c*r ≤ (m:ℝ) → (∀ u : Cell d, (0.9:ℝ)*‖u‖^2 ≤ matrixForm Q u) →
      ∀ (W : Matrix (Fin d) (Fin d) ℝ), W.IsHermitian → W*Q*W=1 →
      (∀ z, ‖Matrix.toEuclideanLin W z‖ ≤ 2*‖z‖) →
      (∀ z, ‖z‖ ≤ 2*‖Matrix.toEuclideanLin W z‖) →
      ∀ (base idx : ℕ), (greenScale base idx:ℝ) ≤ 32*r^(1.05:ℝ) → ∀ (cap : ℕ → ℕ)
        (M : ℕ) (stop : (Fin M → Row) → ℕ), ProposalStoppingRule stop →
      ∀ (w₀ : Fin M → Row), stop w₀+m≤M → ∀ (i : I) (x : Cell d) (elapsed : ℝ), elapsed≤n →
      let E := stoppedProposalHistory stop ⁻¹' {stoppedProposalHistory stop w₀}
      let init := Matrix.toEuclideanLin W ((recordedState T i (List.ofFn w₀) (stop w₀)).1-x)
      let z := r^(-0.01:ℝ)
      let X := stoppedRadius T i W x r (stop w₀)
      let σ := proposalSigma T i x n (greenActive base (greenTopLevel n-base) idx) cap (recordedFailure T i x cap)
      (words ν M) E ≠ 0 → 1-z≤annulusRadius r init → annulusRadius r init≤1+z →
      ∀ (Ω : Type uBM) [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] (P : Measure Ω)
        [IsProbabilityMeasure P] (U : ℝ → Ω → J → ℝ),
        (∀ ω, U 0 ω=0) → (∀ ω j, Continuous (fun t => U t ω j)) → (∀ t, Measurable (U t)) →
        IndependentIncrements P U →
        (∀ s t : ℝ, 0≤s → 0≤t → P.map (fun ω => U t ω-U s ω)=
          (standardNormals J).map (fun w => Real.sqrt |t-s| • w)) →
        StandardBrownianAnnulusLaw d
          ((((Fin (gridCount m) → Cell d × Cell d) × (Fin m → Row)) × Ω) × (Fin M → Row)) →
        (ProbabilityTheory.cond (words ν M) E) {w | inwardAtTicks (X w) (σ w-stop w₀) elapsed (1/2) 2}
          ≤ ENNReal.ofReal (1/5+(4+(6*gaussianDensityConstant)^d)*z) := by
  obtain ⟨R,R1,cross⟩ := stoppedAnnulusCrossing.{uBM,_,_,_} G hd 512 c hc
  refine ⟨R,R1,?_⟩
  intro r large n hn a ha weak splice m ν Q J mlow cov W sym white up low base idx lower cap
    M stop hs w₀ fit i x elapsed hE E init z X σ pos lo hi Ω _ _ _ P _ U zero cont meas ind law std
  let kill := fun w => firstRecordTick (fun u : ℕ => 2 ≤ X w u) (σ w - stop w₀)
  have track (w : Fin M → Row) (_hw : w∈E) (t : ℕ) (ht : t≤m) (alive : t<kill w) :=
    tracking_until_outer T i x n M base idx hn cap W up low r (R1.trans large) lower
      (stop w₀) m t le_rfl fit w ht alive
  have h := cross r large n a ha weak splice mlow cov W sym white M stop hs w₀ fit i x elapsed hE kill
    pos lo hi (by
      intro w hw t ht alive
      have hist : stoppedProposalHistory stop w = stoppedProposalHistory stop w₀ := hw
      have time := congrArg Prod.fst hist
      change stop w = stop w₀ at time
      have pre := congrArg Prod.snd hist
      change (List.ofFn w).take (stop w) = (List.ofFn w₀).take (stop w₀) at pre
      rw [time] at pre
      have tr := track w hw t ht alive
      dsimp only [recordedState] at tr
      rw [pre] at tr
      exact tr) Ω P U zero cont meas ind law std
  change (ProbabilityTheory.cond (words ν M) E) {w | inwardAtTicks (X w) (kill w) elapsed (1/2) 2} ≤ _ at h
  simpa only [kill,inward_trim_outer] using h

#print axioms tracking_until_outer
#print axioms recorded_annulus_crossing
end ORRW.Theorem11.Coupling
