import SpliceGreenInduction

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum JumpClock
variable {d : ℕ} {I F : Type*} [Fintype I] [DecidableEq I] [Fintype F]

omit [Fintype I] in
private theorem unused_mass {L : Type*} [Fintype L] [Nonempty L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (T : Table (Cell d) I L) (rate : PositiveRateTable T) (i : I) :
    (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l=none} := by
  classical
  let B := (activeLabels T i)ᶜ
  have eqn : {l | T i l=none} = (B : Set L) := by ext l; simp [B,activeLabels]
  have size := rate.halfUnused i
  have card : Fintype.card L ≤ 2*B.card := by rw [Finset.card_compl]; omega
  have sizeR : (Fintype.card L : ℝ) ≤ 2*(B.card:ℝ) := by exact_mod_cast card
  have den : 0 < (Fintype.card L : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [eqn,measureReal_def,PMF.toMeasure_apply_finset]
  simp only [PMF.uniformOfFintype_apply,Finset.sum_const,nsmul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_natCast,ENNReal.toReal_inv]
  rw [← div_eq_mul_inv,le_div_iff₀ den]
  linarith

omit [Fintype I] [Fintype F] in
private theorem geometry_tick_bound {L : Type*} {T : Table (Cell d) I L} (G : Geometry F T)
    (r : Rows I L) (z : Cell d × I × Marks (Cell d) I) : ‖(tick T r z).1-z.1‖ ≤ G.step := by
  rcases z with ⟨x,i,H⟩
  cases ht : T i (r i).1 with
  | none => simpa [tick,localTick,ht] using G.step_nonneg
  | some edge =>
    rcases edge with ⟨g,j⟩
    by_cases yes : s((0,i),(g,j)) ∈ H ∨ (r i).2=true
    · simpa [tick,localTick,ht,yes] using G.edge i _ g j ht
    · simpa [tick,localTick,ht,yes] using G.step_nonneg

/-- Conditional periodic Green theorem for all finite marks. The remaining
probability obligations are the earlier-scale child-policy estimate and the
entrance-weighted comparison. Both may use strictly earlier normalized Green
horizons. The reinforcement cutoff and Green constant are fixed before a. -/
theorem periodic_marked_green_of_child_and_entrance_from
    (Γ : PeriodicGraph (Cell d) I) [NeZero (2*Γ.Δ)] (G : Geometry F Γ.table)
    (hd : 4 ≤ d) (connected : LatticeConnected Γ.table) (lat : LatticeTable Γ.table)
    (undirected : ∀ i g j, (g,j) ∈ Γ.nbr i → (-g,i) ∈ Γ.nbr j)
    (K Cv : ℝ) (hK : 0 ≤ K) (hCv : 0 < Cv) (first : ℕ) :
    ∃ (W : Matrix (Fin d) (Fin d) ℝ) (_ : IsUnit W.det) (b₀ N : ℕ), first ≤ N ∧
    ∀ b ≥ b₀, ∀ A : ℝ, 153600 ≤ A →
    ∃ (C Kgreen : ℝ) (a₀ : ℝ≥0∞), 0 < C ∧ 0 < Kgreen ∧ 2⁻¹ ≤ a₀ ∧ a₀ < 1 ∧
      ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₀ ≤ a →
        let S := changeCoordinates W Γ.table
        let ν := tickLaw I (Fin (2*Γ.Δ)) a ha
        let μ := Measure.infinitePi (fun _ : ℕ => ν)
        (∀ n > N, (∀ m < n, SpliceStage S ν m ∧ GreenBound S a ha C m) → SpliceChildAt S ν n K Cv) →
        (∀ n, (∀ m < n, SpliceStage S ν m ∧ GreenBound S a ha C m) → ∀ j, 100*(greenScale b j)^2 < n →
          EntranceFailureFam S a ha A 1 (fun i x => recordedFailure S i x (greenCap A)) n (greenScale b j)) →
        (∀ n, SpliceStage S ν n ∧ GreenBound S a ha C n ∧ GreenBound Γ.table a ha Kgreen n) ∧
        (∀ (v : Cell d × I) (H : Marks (Cell d) I) x,
          (∑' m, μ {ω | (markedJumpVertex Γ.table v H ω m).1=x}) ≤
            ENNReal.ofReal ((a.toReal^H.card)⁻¹*Kgreen/(1+‖x-v.1‖)^2)) ∧
        ∀ v H, ∀ᵐ ω ∂μ, ∀ z, {m | markedJumpVertex Γ.table v H ω m=z}.Finite := by
  obtain ⟨rev,rt,rd⟩ := periodic_reverse_labels Γ undirected
  obtain ⟨_,_,W,inv,a₁,N₁,_,_,_,_,lt,_,spectrum⟩ := periodicHorizonSpectrum G connected rev rt rd
  let S := changeCoordinates W Γ.table
  let Gs := geometryInNewCoordinates G W inv
  let e := matrixCellEquiv W inv
  have noLoop (i l) : S i l ≠ some (0,i) := by
    intro hit
    cases ht : Γ.table i l with
    | none => simp [S,changeCoordinates,ht] at hit
    | some pair =>
      rcases pair with ⟨g,j⟩
      have eqn : (e g = 0 ∧ j = i) := by
        change Matrix.toEuclideanLin W g = 0 ∧ j = i
        simpa [S,changeCoordinates,ht] using hit
      have ge : g = 0 := e.injective (eqn.1.trans e.map_zero.symm)
      exact Γ.positiveRate.loopFree i l g j ht (Prod.ext ge eqn.2)
  have holds (i) : (1/2:ℝ) ≤ ((PMF.uniformOfFintype (Fin (2*Γ.Δ))).toMeasure).real {l | S i l=none} := by
    simpa [S,changeCoordinates] using unused_mass Γ.table Γ.positiveRate i
  obtain ⟨B,N,highN,induct⟩ := normalized_splice_green_induction_from Gs e (tableInLattice_changeCoordinates _ lat W inv)
    hd noLoop holds (geometry_tick_bound Gs) K Cv hK hCv first
  refine ⟨W,inv,max B N₁,N,highN,?_⟩
  intro b hb A hA
  obtain ⟨C,a₂,cp,half,lt₂,close⟩ := induct b ((le_max_left ..).trans hb) A hA
  let D := (1+‖e.symm.toContinuousLinearMap‖)^2
  have dp : 0 < D := by dsimp [D]; positivity
  refine ⟨C,C*D,max a₁ a₂,cp,mul_pos cp dp,half.trans (le_max_right ..),max_lt lt lt₂,?_⟩
  intro a ha weak S' ν μ child entrance
  have weak' := (le_max_right ..).trans weak
  have both := close a ha weak' (by
    intro n high scale sp
    have nt : N₁ ≤ greenTopLevel n := (le_max_right _ _).trans (hb.trans high)
    have hp := le_two_pow (greenTopLevel n)
    have hn : N₁ ≤ n := by nlinarith only [nt,hp,scale,Nat.le_self_pow (by decide : 2 ≠ 0) (2^greenTopLevel n)]
    exact (spectrum a ha ((le_max_left ..).trans weak) n hn sp).1) child entrance
  have original n := greenBound_original_coordinates Γ.table W inv a ha C n (both n).2
  have pos : 0 < a.toReal := ENNReal.toReal_pos
    (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ≥0∞)<2⁻¹) (half.trans weak')))
    (ne_top_of_le_ne_top ENNReal.one_ne_top ha)
  exact ⟨fun n => ⟨(both n).1,(both n).2,original n⟩,
    marked_jump_green_of_fresh_bounds Γ.table a ha pos _ original,
    marked_jump_transience_of_fresh_bounds Γ.table a ha pos _ original⟩

theorem periodic_marked_green_of_child_and_entrance
    (Γ : PeriodicGraph (Cell d) I) [NeZero (2*Γ.Δ)] (G : Geometry F Γ.table)
    (hd : 4 ≤ d) (connected : LatticeConnected Γ.table) (lat : LatticeTable Γ.table)
    (undirected : ∀ i g j, (g,j) ∈ Γ.nbr i → (-g,i) ∈ Γ.nbr j)
    (K Cv : ℝ) (hK : 0 ≤ K) (hCv : 0 < Cv) :
    ∃ (W : Matrix (Fin d) (Fin d) ℝ) (_ : IsUnit W.det) (b₀ N : ℕ),
    ∀ b ≥ b₀, ∀ A : ℝ, 153600 ≤ A →
    ∃ (C Kgreen : ℝ) (a₀ : ℝ≥0∞), 0 < C ∧ 0 < Kgreen ∧ 2⁻¹ ≤ a₀ ∧ a₀ < 1 ∧
      ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₀ ≤ a →
        let S := changeCoordinates W Γ.table
        let ν := tickLaw I (Fin (2*Γ.Δ)) a ha
        let μ := Measure.infinitePi (fun _ : ℕ => ν)
        (∀ n > N, (∀ m < n, GreenBound S a ha C m) → SpliceChildAt S ν n K Cv) →
        (∀ n, (∀ m < n, GreenBound S a ha C m) → ∀ j, 100*(greenScale b j)^2 < n →
          EntranceFailureFam S a ha A 1 (fun i x => recordedFailure S i x (greenCap A)) n (greenScale b j)) →
        (∀ n, SpliceStage S ν n ∧ GreenBound S a ha C n ∧ GreenBound Γ.table a ha Kgreen n) ∧
        (∀ (v : Cell d × I) (H : Marks (Cell d) I) x,
          (∑' m, μ {ω | (markedJumpVertex Γ.table v H ω m).1=x}) ≤
            ENNReal.ofReal ((a.toReal^H.card)⁻¹*Kgreen/(1+‖x-v.1‖)^2)) ∧
        ∀ v H, ∀ᵐ ω ∂μ, ∀ z, {m | markedJumpVertex Γ.table v H ω m=z}.Finite := by
  obtain ⟨W,inv,b,N,_,result⟩ := periodic_marked_green_of_child_and_entrance_from Γ G hd connected lat undirected K Cv hK hCv 0
  refine ⟨W,inv,b,N,?_⟩
  intro k hk A hA
  obtain ⟨C,K,c,hC,hK,half,lt,go⟩ := result k hk A hA
  refine ⟨C,K,c,hC,hK,half,lt,?_⟩
  intro a ha weak S ν μ child ent
  exact go a ha weak (fun n hn prev => child n hn (fun m hm => (prev m hm).2))
    (fun n prev => ent n (fun m hm => (prev m hm).2))

#print axioms periodic_marked_green_of_child_and_entrance
end ORRW.Theorem11.Coupling
