import GlobalSpliceStages

/-! # Simultaneous induction for splices and the normalized Green bound -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum ORRW.ControllerWindowPredicates
variable {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L] [Fintype F]
  [MeasurableSpace L] [MeasurableSingletonClass L]

def SpliceChildAt (T : Table (Cell d) I L) (ν : Measure (Rows I L)) (m : ℕ) (K Cv : ℝ) :=
  ∃ Cf : Cell d → Conc (Cell d), (∀ u,(Cf u).S.u=u) ∧ (∀ u,(Cf u).S.R=(freshB m:ℝ)) ∧
    (∀ u,(Cf u).S.h=freshh (freshB m)) ∧ (∀ u,(Cf u).rho=1/100) ∧
    (∀ u,(Cf u).K+1≤K) ∧ (∀ u,(3/4:ℝ)≤(Cf u).S.p) ∧
    (∀ u,(Cf u).M=visitCap Cv (freshB m)) ∧
    ∀ i u, u ∈ reachableCentres T i m → FreshChildEstimate T i ν m u (Cf u) (Pstar d)

private theorem cutoff_for_splices (N : ℕ) (M : ℝ) (M0 : 0 ≤ M) :
    ∃ c : ℝ≥0∞, c < 1 ∧ ∀ a : ℝ≥0∞, a ≤ 1 → c ≤ a →
      1-a.toReal ≤ 1/((N:ℝ)+1)^201 ∧ (1-a.toReal)*M ≤ 0.0005 := by
  let δ := min (1/((N:ℝ)+1)^201) (0.0005/(1+M))
  have δpos : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨ENNReal.ofReal (1-δ), ENNReal.ofReal_lt_one.mpr (by linarith),?_⟩
  intro a ha ca
  have cmp := (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top ha)).mp ca
  have h : 1-a.toReal ≤ δ := by linarith
  refine ⟨h.trans (min_le_left ..),?_⟩
  have ar : a.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top ha
  have le := (le_div_iff₀ (by positivity : 0 < 1+M)).mp (h.trans (min_le_right ..))
  linarith

/-- Choose the constants before the reinforcement. At horizon n the splice
uses only the Green bound at n-1. The entrance supplier can use every
strictly earlier Green horizon as well. The covariance input may use the
splice estimates already obtained through n. -/
theorem normalized_splice_green_induction_from {T : Table (Cell d) I L} (G : Geometry F T)
    (e : Cell d ≃L[ℝ] Cell d) (lat : TableInLattice T e) (hd : 4 ≤ d)
    (noLoop : ∀ i l, T i l ≠ some (0,i))
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l=none})
    (step : ∀ r z, ‖(tick T r z).1-z.1‖ ≤ G.step) (K Cv : ℝ) (hK : 0 ≤ K) (hCv : 0 < Cv) (first : ℕ) :
    ∃ b₀ N : ℕ, first ≤ N ∧ ∀ b ≥ b₀, ∀ A : ℝ, 153600 ≤ A →
      ∃ (C : ℝ) (a₀ : ℝ≥0∞), 0 < C ∧ 2⁻¹ ≤ a₀ ∧ a₀ < 1 ∧
      ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₀ ≤ a →
        let ν := tickLaw I L a ha
        (∀ n, b ≤ greenTopLevel n → 100*(2^greenTopLevel n)^2 < n → Splices T ν n →
          ∀ u : Cell d, (0.9:ℝ)*‖u‖^2 ≤ (horizonForm T ν G.root n u:ℝ) ∧
            (horizonForm T ν G.root n u:ℝ) ≤ (1.1:ℝ)*‖u‖^2) →
        (∀ n > N, (∀ m < n, SpliceStage T ν m ∧ GreenBound T a ha C m) → SpliceChildAt T ν n K Cv) →
        (∀ n, (∀ m < n, SpliceStage T ν m ∧ GreenBound T a ha C m) → ∀ j, 100*(greenScale b j)^2 < n →
          EntranceFailureFam T a ha A 1 (fun i x => recordedFailure T i x (greenCap A)) n (greenScale b j)) →
        ∀ n, SpliceStage T ν n ∧ GreenBound T a ha C n := by
  obtain ⟨b₀,green⟩ := greenBound_of_recorded_crossings.{0,_,_,_} G hd G.step G.step_nonneg G.edge
  obtain ⟨N₁,stages⟩ := eventually_atTop.mp (spliceStage_of_child_policies G e lat (by omega) noLoop holdHalf
    step K Cv hK hCv)
  let N := max N₁ first
  refine ⟨b₀,N,le_max_right ..,?_⟩
  intro b hb A hA
  let raw := greenUniformConstant A (64*(8*(1+1/(1/2:ℝ))^2)) 1 G.step b
  let C := max 1 raw
  have C0 : 0 < C := zero_lt_one.trans_le (le_max_left ..)
  let M := 2*C*(3*(1+G.step)^2)^G.height*(2*K+4)
  have js := G.step_nonneg
  have M0 : 0 ≤ M := by dsimp [M]; positivity
  obtain ⟨c,ct,close⟩ := cutoff_for_splices N M M0
  refine ⟨C,max 2⁻¹ c,C0,le_max_left ..,max_lt (by norm_num) ct,?_⟩
  intro a ha weak ν spectrum children entrances n
  have half := (le_max_left ..).trans weak
  obtain ⟨near,budget⟩ := close a ha ((le_max_right ..).trans weak)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have prev (m) (lt : m<n) := (ih m lt).2
    have sp : SpliceStage T ν n := by
      by_cases large : N < n
      · obtain ⟨Cf,hu,hR,hh,hρ,hKc,hp,hM,policy⟩ := children n large ih
        apply stages n ((le_max_left ..).trans large.le) a ha half C C0.le _ (prev (n-1) (by omega)) Cf hu hR hh hρ hKc hp hM policy
        dsimp [M] at budget
        linarith only [budget]
      · exact spliceStage_initial T a ha (N := N+1) (by omega) (by simpa using near)
    have through (m) (hm : m≤n) : SpliceStage T ν m := by
      rcases hm.lt_or_eq with lt | rfl
      · exact (ih m lt).1
      · exact sp
    refine ⟨sp,?_⟩
    have rawBound := green b hb a ha half A hA n through (entrances n ih) (by
      intro bt scale
      exact ⟨greenBrownianInput_of_realization (by omega : 3 ≤ d) (Levy.standardRealizationAt_all I L n),
        spectrum n bt scale (splices_of_stages T ν n through)⟩)
    intro i x supply fit
    exact (rawBound i x supply fit).trans (div_le_div_of_nonneg_right (le_max_right ..) (sq_nonneg _))

theorem normalized_splice_green_induction {T : Table (Cell d) I L} (G : Geometry F T)
    (e : Cell d ≃L[ℝ] Cell d) (lat : TableInLattice T e) (hd : 4 ≤ d)
    (noLoop : ∀ i l, T i l ≠ some (0,i))
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l=none})
    (step : ∀ r z, ‖(tick T r z).1-z.1‖ ≤ G.step) (K Cv : ℝ) (hK : 0 ≤ K) (hCv : 0 < Cv) :
    ∃ b₀ N : ℕ, ∀ b ≥ b₀, ∀ A : ℝ, 153600 ≤ A →
      ∃ (C : ℝ) (a₀ : ℝ≥0∞), 0 < C ∧ 2⁻¹ ≤ a₀ ∧ a₀ < 1 ∧
      ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₀ ≤ a →
        let ν := tickLaw I L a ha
        (∀ n, b ≤ greenTopLevel n → 100*(2^greenTopLevel n)^2 < n → Splices T ν n →
          ∀ u : Cell d, (0.9:ℝ)*‖u‖^2 ≤ (horizonForm T ν G.root n u:ℝ) ∧
            (horizonForm T ν G.root n u:ℝ) ≤ (1.1:ℝ)*‖u‖^2) →
        (∀ n > N, (∀ m < n, GreenBound T a ha C m) → SpliceChildAt T ν n K Cv) →
        (∀ n, (∀ m < n, GreenBound T a ha C m) → ∀ j, 100*(greenScale b j)^2 < n →
          EntranceFailureFam T a ha A 1 (fun i x => recordedFailure T i x (greenCap A)) n (greenScale b j)) →
        ∀ n, SpliceStage T ν n ∧ GreenBound T a ha C n := by
  obtain ⟨b,N,_,result⟩ := normalized_splice_green_induction_from G e lat hd noLoop holdHalf step K Cv hK hCv 0
  refine ⟨b,N,?_⟩
  intro k hk A hA
  obtain ⟨C,c,hC,half,lt,go⟩ := result k hk A hA
  refine ⟨C,c,hC,half,lt,?_⟩
  intro a ha weak ν spec child ent
  exact go a ha weak spec (fun n hn prev => child n hn (fun m hm => (prev m hm).2))
    (fun n prev => ent n (fun m hm => (prev m hm).2))

#print axioms normalized_splice_green_induction
end ORRW.Theorem11.Coupling
