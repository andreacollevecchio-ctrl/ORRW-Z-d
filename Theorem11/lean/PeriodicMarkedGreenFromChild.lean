import PeriodicMarkedControllerGreen
import PeriodicEntranceFromController

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum JumpClock ORRW.ControllerWindowPredicates

private theorem fresh_scale_fit (m : ℕ) : 400*(freshB m)^2 ≤ m := by
  have s : 20*(freshB m : ℝ) ≤ Real.sqrt m := by linarith [freshB_le_sqrt m]
  have p := pow_le_pow_left₀ (by positivity : 0 ≤ 20*(freshB m : ℝ)) s 2
  have sm := Real.sq_sqrt (Nat.cast_nonneg m)
  have result : 400*(freshB m : ℝ)^2 ≤ (m : ℝ) := by nlinarith only [p,sm]
  exact_mod_cast result

/-- The child policy at the actual smaller radius supplies the splice window
estimate, including the padded horizon required by the policy. -/
theorem spliceChildAt_of_childData {d : ℕ} {I L : Type*} [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (T : Table (Cell d) I L)
    (a : ℝ≥0∞) (ha : a ≤ 1) (Cv Kc : ℝ) (m : ℕ) (hm : 4 ≤ m)
    (cd : ChildData T a ha Cv (Pstar d) Kc (freshB m)) :
    SpliceChildAt T (tickLaw I L a ha) m (Kc+1) Cv := by
  obtain ⟨C,hu,hR,hh,hρ,hK,hp,hM,child⟩ := cd
  refine ⟨C,hu,hR,hh,hρ,fun u => add_le_add_right (hK u) 1,hp,hM,?_⟩
  intro i u _
  let R := freshB m
  have fit : 400*R^2 ≤ m := fresh_scale_fit m
  have eq : m - R^2 + R^2 = m := by omega
  have bound := child (100*R^2+1) (Nat.lt_succ_self _) i u (m-R^2) (by omega)
  rw [eq] at bound
  exact bound

/-- Green and marked genuine-jump transience from the concrete child estimate.
At horizon n the child estimate may use the splice and Green bounds at smaller horizons. The scale
threshold is independent of both the reinforcement and the Green constant. -/
theorem periodic_marked_green_of_child_data {d : ℕ} {I F : Type*} [Fintype I] [DecidableEq I]
    [Fintype F] (Γ : PeriodicGraph (Cell d) I) [NeZero (2*Γ.Δ)] (G : Geometry F Γ.table)
    (hd : 4 ≤ d) (connected : LatticeConnected Γ.table) (lat : LatticeTable Γ.table)
    (undirected : ∀ i g j, (g,j) ∈ Γ.nbr i → (-g,i) ∈ Γ.nbr j)
    (A Cv Kc : ℝ) (hA : 153600 ≤ A) (hAC : A ≤ Cv) (hKc : 0 ≤ Kc) (R0 : ℕ) :
    ∃ (W : Matrix (Fin d) (Fin d) ℝ) (_ : IsUnit W.det) (b₀ : ℕ), ∀ b ≥ b₀,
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
  obtain ⟨W,inv,bG,N,hn,close⟩ := periodic_marked_green_of_child_and_entrance_from Γ G hd
    connected lat undirected (Kc+1) Cv (by linarith) hCv (max T₀ 4)
  let S := changeCoordinates W Γ.table
  let Gs := geometryInNewCoordinates G W inv
  let Pc := Pstar d
  obtain ⟨_,room⟩ := fresh_exponent_room (by omega : 1 ≤ d)
  obtain ⟨bE,hE⟩ := eventually_atTop.1 (entranceAtScale_uniform_periodic Γ G lat W inv Cv Pc Kc A
    hCv hAC (by linarith) hKc room)
  refine ⟨W,inv,max (max bG bE) (20*R0+2),?_⟩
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

/-- Sufficient child induction step on the spatial scale. At its base the
smaller-scale premise is empty. The Green horizon needed by the controller
is at most four times the square of its scale. -/
theorem periodic_marked_green_of_child_step {d : ℕ} {I F : Type*} [Fintype I] [DecidableEq I]
    [Fintype F] (Γ : PeriodicGraph (Cell d) I) [NeZero (2*Γ.Δ)] (G : Geometry F Γ.table)
    (hd : 4 ≤ d) (connected : LatticeConnected Γ.table) (lat : LatticeTable Γ.table)
    (undirected : ∀ i g j, (g,j) ∈ Γ.nbr i → (-g,i) ∈ Γ.nbr j)
    (A Cv Kc : ℝ) (hA : 153600 ≤ A) (hAC : A ≤ Cv) (hKc : 0 ≤ Kc) (R0 : ℕ) :
    ∃ (W : Matrix (Fin d) (Fin d) ℝ) (_ : IsUnit W.det) (b₀ : ℕ), ∀ b ≥ b₀,
    ∃ (C Kgreen : ℝ) (a₀ : ℝ≥0∞), 0 < C ∧ 0 < Kgreen ∧ 2⁻¹ ≤ a₀ ∧ a₀ < 1 ∧
      ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₀ ≤ a →
        let S := changeCoordinates W Γ.table
        let ν := tickLaw I (Fin (2*Γ.Δ)) a ha
        let μ := Measure.infinitePi (fun _ : ℕ => ν)
        (∀ R ≥ R0,
          (∀ r ≥ R0, r < R → ChildData S a ha Cv (Pstar d) Kc r) →
          (∀ m ≤ 4*R^2, SpliceStage S ν m ∧ GreenBound S a ha C m) → ChildData S a ha Cv (Pstar d) Kc R) →
        (∀ n, SpliceStage S ν n ∧ GreenBound S a ha C n ∧ GreenBound Γ.table a ha Kgreen n) ∧
        (∀ (v : Cell d × I) (H : Marks (Cell d) I) x,
          (∑' m, μ {ω | (markedJumpVertex Γ.table v H ω m).1=x}) ≤
            ENNReal.ofReal ((a.toReal^H.card)⁻¹*Kgreen/(1+‖x-v.1‖)^2)) ∧
        ∀ v H, ∀ᵐ ω ∂μ, ∀ z, {m | markedJumpVertex Γ.table v H ω m=z}.Finite := by
  obtain ⟨W,inv,B,assemble⟩ := periodic_marked_green_of_child_data Γ G hd connected lat undirected
    A Cv Kc hA hAC hKc R0
  refine ⟨W,inv,B,?_⟩
  intro b hb
  obtain ⟨C,K,c,hC,hK,half,lt,close⟩ := assemble b hb
  refine ⟨C,K,c,hC,hK,half,lt,?_⟩
  intro a ha weak S ν μ step
  apply close a ha weak
  intro n prior R
  induction R using Nat.strong_induction_on with
  | h R ih =>
    intro base fit
    apply step R base
    · intro r hr less
      have sq := Nat.pow_le_pow_left less.le 2
      exact ih r less hr (by omega)
    · intro m hm
      exact prior m (by omega)

#print axioms periodic_marked_green_of_child_step
#print axioms ORRW.RecordedScaleComparison.observed_retry_atom_uniform
#print axioms recorded_atom_probability_uniform_law
#print axioms recorded_comparison_weighted_uniform
#print axioms entrance_failure_scale_uniform
#print axioms entrance_failure_scale_of_child_policies_uniform
#print axioms normalized_splice_green_induction_from
#print axioms periodic_marked_green_of_child_and_entrance_from
#print axioms spliceChildAt_of_childData
#print axioms periodic_marked_green_of_child_data
end ORRW.Theorem11.Coupling
