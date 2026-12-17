import PeriodicMarkedGreenFromChild
import InitialSpectrumStep

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum JumpClock
variable {d : ℕ} {I F : Type*} [Fintype I] [DecidableEq I] [Fintype F]


open private unused_mass geometry_tick_bound
  from PeriodicMarkedControllerGreen
open private fresh_scale_fit from PeriodicMarkedGreenFromChild
open ORRW.ControllerWindowPredicates

/-- The same normalized coordinates can be used for all Green horizons.
The spectral hypothesis only concerns horizons with a splice certificate. -/
theorem selected_green_stage
    (Γ : PeriodicGraph (Cell d) I) [NeZero (2*Γ.Δ)] (G : Geometry F Γ.table)
    (hd : 4 ≤ d) (lat : LatticeTable Γ.table)
    (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det)
    (a₁ : ℝ≥0∞) (N₁ : ℕ) (lt₁ : a₁ < 1)
    (spectrum : InitialSpectrum (changeCoordinates W Γ.table) G.root a₁ N₁)
    (K Cv : ℝ) (hK : 0 ≤ K) (hCv : 0 < Cv) (first : ℕ) :
    ∃ (b₀ N : ℕ), first ≤ N ∧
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
  refine ⟨max B N₁,N,highN,?_⟩
  intro b hb A hA
  obtain ⟨C,a₂,cp,half,lt₂,close⟩ := induct b ((le_max_left ..).trans hb) A hA
  let D := (1+‖e.symm.toContinuousLinearMap‖)^2
  have dp : 0 < D := by dsimp [D]; positivity
  refine ⟨C,C*D,max a₁ a₂,cp,mul_pos cp dp,half.trans (le_max_right ..),max_lt lt₁ lt₂,?_⟩
  intro a ha weak S' ν μ child entrance
  have weak' := (le_max_right ..).trans weak
  have both := close a ha weak' (by
    intro n high scale sp
    have nt : N₁ ≤ greenTopLevel n := (le_max_right _ _).trans (hb.trans high)
    have hp := le_two_pow (greenTopLevel n)
    have hn : N₁ ≤ n := by nlinarith only [nt,hp,scale,Nat.le_self_pow (by decide : 2 ≠ 0) (2^greenTopLevel n)]
    exact spectrum a ha ((le_max_left ..).trans weak) n hn sp) child entrance
  have original n := greenBound_original_coordinates Γ.table W inv a ha C n (both n).2
  have pos : 0 < a.toReal := ENNReal.toReal_pos
    (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ≥0∞)<2⁻¹) (half.trans weak')))
    (ne_top_of_le_ne_top ENNReal.one_ne_top ha)
  exact ⟨fun n => ⟨(both n).1,(both n).2,original n⟩,
    marked_jump_green_of_fresh_bounds Γ.table a ha pos _ original,
    marked_jump_transience_of_fresh_bounds Γ.table a ha pos _ original⟩

/-- Reduce both the splice and entrance steps to child data in those coordinates. -/
theorem selected_green_data {d : ℕ} {I F : Type*} [Fintype I] [DecidableEq I]
    [Fintype F] (Γ : PeriodicGraph (Cell d) I) [NeZero (2*Γ.Δ)] (G : Geometry F Γ.table)
    (hd : 4 ≤ d) (lat : LatticeTable Γ.table)
    (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det)
    (a₁ : ℝ≥0∞) (N₁ : ℕ) (lt₁ : a₁ < 1)
    (spectrum : InitialSpectrum (changeCoordinates W Γ.table) G.root a₁ N₁)
    (A Cv Kc : ℝ) (hA : 153600 ≤ A) (hAC : A ≤ Cv) (hKc : 0 ≤ Kc) (R0 : ℕ) :
    ∃ (b₀ : ℕ), ∀ b ≥ b₀,
    ∃ (C Kgreen : ℝ) (a₀ : ℝ≥0∞), 0 < C ∧ 0 < Kgreen ∧ 2⁻¹ ≤ a₀ ∧ a₀ < 1 ∧
      ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₀ ≤ a →
        let S := changeCoordinates W Γ.table
        let ν := tickLaw I (Fin (2*Γ.Δ)) a ha
        let μ := Measure.infinitePi (fun _ : ℕ => ν)
        (∀ n, (∀ m < n, SpliceStage S ν m ∧ GreenBound S a ha C m) →
          ∀ R ≥ R0, 100*R^2 < n → ChildData S a ha Cv (Pstar d) Kc R) →
        (∀ n, SpliceStage S ν n ∧ GreenBound S a ha C n ∧ GreenBound Γ.table a ha Kgreen n) ∧
        (∀ (v : Cell d × I) (H : Marks (Cell d) I) x,
          (∑' m, μ {ω | (markedJumpVertex Γ.table v H ω m).1=x}) ≤
            ENNReal.ofReal ((a.toReal^H.card)⁻¹*Kgreen/(1+‖x-v.1‖)^2)) ∧
        ∀ v H, ∀ᵐ ω ∂μ, ∀ z, {m | markedJumpVertex Γ.table v H ω m=z}.Finite := by
  have hCv : 0 < Cv := by linarith
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.1 (eventually_freshB_ge R0)
  obtain ⟨bG,N,hn,close⟩ := selected_green_stage Γ G hd lat W inv a₁ N₁ lt₁ spectrum
    (Kc+1) Cv (by linarith) hCv (max T₀ 4)
  let S := changeCoordinates W Γ.table
  let Gs := geometryInNewCoordinates G W inv
  let Pc := Pstar d
  obtain ⟨_,room⟩ := fresh_exponent_room (by omega : 1 ≤ d)
  obtain ⟨bE,hE⟩ := eventually_atTop.1 (entranceAtScale_uniform_periodic Γ G lat W inv Cv Pc Kc A
    hCv hAC (by linarith) hKc room)
  refine ⟨max (max bG bE) (20*R0+2),?_⟩
  intro b hb
  obtain ⟨C,K,c,hC,hK,half,lt,green⟩ := close b (by omega) A hA
  let D := 2*C*(3*(1+Gs.step)^2)^Gs.height*((Kc+40000*Cv+1)/2+(Kc+1)+3)
  have Dpos : 0 < D := by dsimp [D]; have := Gs.step_nonneg; positivity
  let δ := min (1/2:ℝ) (0.0005/D)
  have δpos : 0 < δ := lt_min (by norm_num) (by positivity)
  let q := ENNReal.ofReal (1-δ)
  have qlt : q < 1 := ENNReal.ofReal_lt_one.mpr (by linarith)
  refine ⟨C,K,max c q,hC,hK,half.trans (le_max_left ..),max_lt lt qlt,?_⟩
  intro a ha aa S' ν μ child
  have ca := (le_max_left ..).trans aa
  have qa := (le_max_right ..).trans aa
  have weak := half.trans ca
  have qa' := (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top ha)).mp qa
  have small : (1-a.toReal)*D ≤ 0.0005 := by
    apply (le_div_iff₀ Dpos).mp
    exact (show 1-a.toReal ≤ δ by linarith).trans (min_le_right ..)
  apply green a ha ca
  · intro n hlarge prev
    have Rfit := fresh_scale_fit n
    have ge := hT₀ n (by omega)
    exact spliceChildAt_of_childData S a ha Cv Kc n (by omega)
      (child n prev (freshB n) ge (by omega))
  · intro n prev j high
    let k := greenScale b j
    have bk : b ≤ k := (le_two_pow b).trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right b j))
    change 100*k^2 < n at high
    have hk : 20*R0+2 ≤ k := by omega
    have cd := child n prev k (by omega) high
    have qk : k/20 ≤ k := Nat.div_le_self _ _
    have q2 := Nat.pow_le_pow_left qk 2
    have fd := freshData_of_childData S a ha Cv Pc (Kc+1) Kc (le_refl _) k (by omega)
      (child n prev (k/20) (by omega) (by omega))
    obtain ⟨Cf,cu,cR,ch,cρ,cK,cp,cM,fresh⟩ := fd
    obtain ⟨Cw,wu,wR,wh,wρ,wK,wp,wM,policy⟩ := cd
    have budget : 2*(1-a.toReal)*C*(3*(1+Gs.step)^2)^Gs.height*
        ((Kc+40000*Cv+1)/2+(Kc+1)+3) ≤ 0.0005 := by
      dsimp only [D] at small
      linarith only [small]
    exact hE k (by omega) a ha weak C hC.le budget (prev (k^2-1) (by omega)).2
      Cf cu cR ch cρ cK cp cM fresh Cw wu wR wh wρ wK wp wM n (policy n high)

end ORRW.Theorem11.Coupling
