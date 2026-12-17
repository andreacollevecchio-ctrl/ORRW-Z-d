import SpliceInitialScales

/-! # Initial splice scales in the periodic Green theorem -/
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum JumpClock
variable {d : ℕ} {I L : Type*}

private theorem small_splice_cutoff (N : ℕ) :
    ∃ c : ℝ≥0∞, c < 1 ∧ ∀ a : ℝ≥0∞, a ≤ 1 → c ≤ a → 1-a.toReal ≤ 1/((N:ℝ)+1)^201 := by
  let δ := 1/((N:ℝ)+1)^201
  have pos : 0 < δ := by dsimp [δ]; positivity
  refine ⟨ENNReal.ofReal (1-δ), (ENNReal.ofReal_lt_one).mpr (by linarith),?_⟩
  intro a ha ca
  have finite := ne_top_of_le_ne_top ENNReal.one_ne_top ha
  have order := (ENNReal.ofReal_le_iff_le_toReal finite).mp ca
  linarith

/-- Fix a finite initial cutoff before the reinforcement threshold is chosen.
Only splice horizons strictly past that cutoff remain as inputs. -/
theorem periodic_green_of_large_splices {F : Type*} [Fintype I] [DecidableEq I] [Fintype F]
    (Γ : PeriodicGraph (Cell d) I) [NeZero (2*Γ.Δ)] (G : Geometry F Γ.table)
    (hd : 4 ≤ d) (connected : LatticeConnected Γ.table)
    (undirected : ∀ i g j, (g,j) ∈ Γ.nbr i → (-g,i) ∈ Γ.nbr j) (N : ℕ) :
    ∃ (W : Matrix (Fin d) (Fin d) ℝ) (_ : IsUnit W.det) (a₀ : ℝ≥0∞) (b₀ : ℕ),
      2⁻¹ ≤ a₀ ∧ a₀ < 1 ∧ ∀ b ≥ b₀, ∀ A : ℝ, 153600 ≤ A → ∃ K : ℝ, 0 < K ∧
      ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₀ ≤ a →
        let S := changeCoordinates W Γ.table
        let ν := tickLaw I (Fin (2*Γ.Δ)) a ha
        let μ := Measure.infinitePi (fun _ : ℕ => ν)
        (∀ m > N, SpliceStage S ν m) →
        (∀ n j, 100*(greenScale b j)^2 < n →
          EntranceFailureFam S a ha A 1 (fun i x => recordedFailure S i x (greenCap A)) n (greenScale b j)) →
        (∀ n, GreenBound Γ.table a ha K n) ∧
        (∀ v x, (∑' m, μ {ω | (freshJumpVertex Γ.table v ω m).1=x}) ≤ ENNReal.ofReal (K/(1+‖x-v.1‖)^2)) ∧
        ∀ v, ∀ᵐ ω ∂μ, ∀ z, {m | freshJumpVertex Γ.table v ω m=z}.Finite := by
  obtain ⟨W,inv,a₁,b₀,half,one,bound⟩ :=
    periodic_fresh_green_of_controller_inputs Γ G hd connected undirected
  obtain ⟨c,clt,cut⟩ := small_splice_cutoff N
  refine ⟨W,inv,max a₁ c,b₀,half.trans (le_max_left ..),max_lt one clt,?_⟩
  intro b hb A hA
  obtain ⟨K,hK,est⟩ := bound b hb A hA
  refine ⟨K,hK,?_⟩
  intro a ha aa S ν μ stages entrances
  apply est a ha (le_trans (le_max_left ..) aa) _ entrances
  intro m
  by_cases large : N < m
  · exact stages m large
  · apply spliceStage_initial S a ha (N := N+1) (by omega)
    simpa using cut a ha ((le_max_right ..).trans aa)

/-- At a=1 every row has all its acceptance bits set, almost surely. -/
theorem all_coins_one [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (M : ℕ) :
    ∀ᵐ w ∂(words (tickLaw I L 1 le_rfl) M), ∀ j : Fin M, ∀ i : I, (w j i).2 = true := by
  apply ae_all_iff.mpr
  intro j
  apply ae_all_iff.mpr
  intro i
  apply (ae_iff_prob_eq_one (measurable_of_countable _)).mpr
  simpa using prefix_pass_mass (I := I) (L := L) 1 le_rfl j.isLt univ (fun _ => i)

private theorem no_recorded_failure_of_pass (T : Table (Cell d) I L) (i : I) (x : Cell d)
    (cap : ℕ → ℕ) (k : ℕ) (p : List (Rows I L)) (pass : ∀ r ∈ p, ∀ l : I, (r l).2 = true) :
    ¬ recordedFailure T i x cap k p := by
  rintro ⟨s,_,_,_,_,_,excess⟩
  let tail := p.drop s
  let w : Fin tail.length → Rows I L := fun j => tail[j.val]
  have list : List.ofFn w = tail := List.ofFn_getElem tail
  let state := recordedState T i p s
  have safe : w ∈ referencePasses T state.2.1 tail.length := by
    intro j
    apply pass (w j)
    exact List.mem_of_mem_drop (List.getElem_mem ..)
  have eq := offset_zero_of_referencePasses T state safe (t := p.length-s) (by simp [tail])
  rw [list] at eq
  change (k:ℝ)^(0.13:ℝ) < ‖recordedOffset T state tail (p.length-s)‖ at excess
  rw [eq, norm_zero] at excess
  exact (not_lt_of_ge (Real.rpow_nonneg (Nat.cast_nonneg k) _)) excess

/-- At the unreinforced endpoint the recorded excess event has zero mass at
every centre, scale and horizon. This discharges the entrance-weighted premise. -/
theorem entranceFailureFam_one [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (T : Table (Cell d) I L) (A : ℝ) (n k : ℕ) :
    EntranceFailureFam T 1 le_rfl A 1 (fun i x => recordedFailure T i x (greenCap A)) n k := by
  intro i x M fit act large μ σ R
  have zero : μ {w | ∃ t < σ w, recordedFailure T i x (greenCap A) k ((List.ofFn w).take t)} = 0 := by
    apply le_antisymm _ (zero_le _)
    rw [← measure_empty (μ := μ)]
    apply measure_mono_ae
    filter_upwards [all_coins_one (I := I) (L := L) M] with w pass
    rintro ⟨t,_,fail⟩
    apply no_recorded_failure_of_pass T i x (greenCap A) k _ _ fail
    intro r hr l
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_take hr)
    exact pass j l
  rw [measureReal_def,zero,ENNReal.toReal_zero]
  positivity

/-- The fresh periodic Green bound and transience at a=1, from graph data alone. -/
theorem periodic_unreinforced_green {F : Type*} [Fintype I] [DecidableEq I] [Fintype F]
    (Γ : PeriodicGraph (Cell d) I) [NeZero (2*Γ.Δ)] (G : Geometry F Γ.table)
    (hd : 4 ≤ d) (connected : LatticeConnected Γ.table)
    (undirected : ∀ i g j, (g,j) ∈ Γ.nbr i → (-g,i) ∈ Γ.nbr j) :
    ∃ K : ℝ, 0 < K ∧
      let μ := Measure.infinitePi (fun _ : ℕ => tickLaw I (Fin (2*Γ.Δ)) 1 le_rfl)
      (∀ n, GreenBound Γ.table 1 le_rfl K n) ∧
      (∀ v x, (∑' m, μ {ω | (freshJumpVertex Γ.table v ω m).1=x}) ≤ ENNReal.ofReal (K/(1+‖x-v.1‖)^2)) ∧
      ∀ v, ∀ᵐ ω ∂μ, ∀ z, {m | freshJumpVertex Γ.table v ω m=z}.Finite := by
  obtain ⟨W,_,a₀,b₀,_,one,bound⟩ := periodic_fresh_green_of_controller_inputs Γ G hd connected undirected
  obtain ⟨K,hK,est⟩ := bound b₀ le_rfl 153600 le_rfl
  exact ⟨K,hK,est 1 le_rfl one.le (spliceStage_one _) (fun n j _ => entranceFailureFam_one _ _ n _)⟩

#print axioms periodic_green_of_large_splices
#print axioms all_coins_one
#print axioms entranceFailureFam_one
#print axioms periodic_unreinforced_green
end ORRW.Theorem11.Coupling
