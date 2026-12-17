import CapReturnCrossing

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal Topology
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum
universe uBM

/-- A crossing at base 8k is also a crossing at base 2k, two dyadic labels higher. -/
theorem annulusBody_of_capCrossing {d : ℕ} {I L : Type*}
    [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]
    (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a≤1) (W : Matrix (Fin d) (Fin d) ℝ)
    (A J C : ℝ) (failure : ℕ → List (Rows I L) → Prop) (n k : ℕ) (i : I) (x : Cell d)
    (M : ℕ) (act : Finset ℕ) (J0 : 0 ≤ J) (edge : ∀ i l u j, T i l = some (u,j) → ‖u‖ ≤ J)
    (up : ∀ z : Cell d, ‖Matrix.toEuclideanLin W z‖ ≤ 2*‖z‖)
    (large : 2*J < 8*(k:ℝ)) (k0 : ℕ) (near : labelRadius (8*(k:ℝ)) k0 ≤ ‖Matrix.toEuclideanLin W x‖)
    (cross : CapReturnCrossing T a ha W A failure n k i x M act (2*J+1) C) :
    AnnulusBody T a ha W A failure C n i x M act (8*(k:ℝ)) k0 := by
  unfold AnnulusBody
  intro X kill μ j _ w l lab c E pos
  let s := 8*(k:ℝ)
  have hs : 0 < s := by dsimp [s]; linarith
  have obs := proposalRadiusObserved T i W x (M := M)
  have stop := proposalSigma_stop T i x n act (greenCap A) failure M
  have crule : ProposalStoppingRule c := fun w v past => congrArg Prod.fst
    (radialRecord_observed X obs kill stop s k0 j w v past)
  have cb : ∀ v, c v ≤ n+1 := fun v => (radialRecord_valid (X v) s (kill v) k0 j).1.trans
    (proposalSigma_le T i x n act (greenCap A) failure v)
  have live := (radialRecord_valid (X w) s (kill w) k0 j).2.2 l lab
  have initial : labelRadius s k0 ≤ X w 0 := by
    simpa only [X,s,PathMaximum.pos,List.take_zero,run,List.foldl_nil,zero_sub,map_neg,norm_neg] using near
  have jump t : |X w (t+1)-X w t| ≤ 2*J :=
    radialNormStep W x _ _ J up (proposalStepBound T i J J0 edge (List.ofFn w) t)
  have err := radialRecord_overshoot (X w) s (2*J) (kill w) k0 hs large (by linarith)
    initial jump j (l+1) lab live
  have radius : labelRadius (2*(k:ℝ)) (l+2+1) = labelRadius s (l+1) := by
    simp only [labelRadius,s,pow_succ]; ring
  have win : |X w (c w) - labelRadius (2*(k:ℝ)) (l+2+1)| ≤ 2*J+1 := by
    rw [radius]; exact le_trans err (by linarith)
  have key := cross c crule cb w live (l+2) win pos
  rw [radius] at key
  refine (measure_mono ?_).trans key
  intro v hv
  obtain ⟨q,hq,hkill,hit,outer⟩ := hv
  refine ⟨q,hq,hkill,?_,?_⟩
  · rw [stoppedRadius_atTick] at hit
    simpa only [Nat.floor_natCast] using hit
  · intro t ht
    have h := outer t ht
    rw [stoppedRadius_atTick] at h
    simpa only [Nat.floor_natCast] using h

/-- Standard driving Brownian motion at a horizon, with the annulus law on the joint
coupling spaces used by the stopped crossing theorem. -/
def GreenBrownianInput (d : ℕ) (I L : Type*) [Fintype I] [Fintype L] [MeasurableSpace L] (n : ℕ) : Prop :=
  ∃ (Ω : Type uBM) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nonempty Ω)
    (P : Measure Ω) (_ : IsProbabilityMeasure P) (U : ℝ → Ω → (Fin n → Rows I L) → ℝ),
    (∀ ω, U 0 ω = 0) ∧ (∀ ω j, Continuous (fun t => U t ω j)) ∧ (∀ t, Measurable (U t)) ∧
    IndependentIncrements P U ∧
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → P.map (fun ω => U t ω - U s ω) =
      (standardNormals (Fin n → Rows I L)).map (fun w => Real.sqrt |t-s| • w)) ∧
    ∀ m N : ℕ, StandardBrownianAnnulusLaw d
      ((((Fin (gridCount m) → Cell d × Cell d) × (Fin m → Rows I L)) × Ω) × (Fin N → Rows I L))

/-- Choose the Green base after fixing the geometric step bound. The return and entrance
crossing inputs are proved on every call using the same horizon-specific whitening. -/
theorem greenBound_of_recorded_crossings {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L]
    [Nonempty L] [Fintype F] [MeasurableSpace L] [MeasurableSingletonClass L]
    {T : Table (Cell d) I L} (G : Geometry F T) (hd : 4 ≤ d) (J : ℝ) (J0 : 0 ≤ J)
    (edge : ∀ i l u j, T i l = some (u,j) → ‖u‖ ≤ J) :
    ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 2⁻¹ ≤ a →
    ∀ A : ℝ, 153600 ≤ A → ∀ n : ℕ,
      let ν := tickLaw I L a ha
      let fail := fun i x => recordedFailure T i x (greenCap A)
      (∀ m ≤ n, SpliceStage T ν m) →
      (∀ j, 100*(greenScale b j)^2 < n → EntranceFailureFam T a ha A 1 fail n (greenScale b j)) →
      (b ≤ greenTopLevel n → 100*(2^greenTopLevel n)^2 < n →
        GreenBrownianInput.{uBM,_,_} d I L n ∧
        (∀ u : Cell d, (0.9:ℝ)*‖u‖^2 ≤ (horizonForm T ν G.root n u:ℝ) ∧
          (horizonForm T ν G.root n u:ℝ) ≤ (1.1:ℝ)*‖u‖^2)) →
      GreenBound T a ha (greenUniformConstant A (64*(8*(1+1/(1/2:ℝ))^2)) 1 J b) n := by
  let C := 4+(6*gaussianDensityConstant)^d
  have hC : 0 ≤ C := by dsimp [C,gaussianDensityConstant]; positivity
  obtain ⟨K,hK,credit⟩ := radialCredit C hC
  obtain ⟨B,assemble⟩ := greenBound_of_horizon_inputs.{uBM,_,_,_} G hd
  obtain ⟨R,cross⟩ := hierarchy_crossing_of_recorded.{uBM,_,_,_} G hd J J0 edge
  have lim : Tendsto (fun r : ℝ => K*r^(-0.01:ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := K)).mul (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.01))
  obtain ⟨r0,small⟩ := eventually_atTop.mp (lim.eventually_le_const (by norm_num : (0:ℝ)<1/2))
  refine ⟨max (max B R) ⌈max r0 (2*J+2)⌉₊,?_⟩
  intro b hb a ha weak A hA n ν fail sp ent data
  have bB : B ≤ b := (le_max_left B R).trans ((le_max_left _ _).trans hb)
  have bR : R ≤ b := (le_max_right B R).trans ((le_max_left _ _).trans hb)
  have cut : max r0 (2*J+2) ≤ (b:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hb)
  have bk j : b ≤ greenScale b j := (Nat.le_add_right b j).trans (le_two_pow (b+j))
  have scale j : (b:ℝ) ≤ (greenScale b j:ℝ) := by exact_mod_cast bk j
  have step j : 2*J+1 < 2*(greenScale b j:ℝ) := by linarith [scale j,(le_max_right r0 (2*J+2)).trans cut]
  have rad j : r0 ≤ 2*(greenScale b j:ℝ) := by linarith [scale j,(le_max_left r0 (2*J+2)).trans cut,Nat.cast_nonneg (greenScale b j) (α := ℝ)]
  have rad8 j : r0 ≤ 8*(greenScale b j:ℝ) := by linarith [rad j,Nat.cast_nonneg (greenScale b j) (α := ℝ)]
  have step8 j : 2*J < 8*(greenScale b j:ℝ) := by linarith [step j,Nat.cast_nonneg (greenScale b j) (α := ℝ)]
  apply assemble a ha weak A J C K hA J0 edge hC hK credit b bB (step8 0) (small _ (rad8 0)) n sp ent
  · intro bt sq
    obtain ⟨⟨Ω,mΩ,sΩ,neΩ,P,pr,U,zero,cont,meas,ind,law,_⟩,spec⟩ := data bt sq
    exact ⟨⟨Ω,mΩ,sΩ,neΩ,P,pr,U,zero,cont,meas,ind,law⟩,spec⟩
  · intro bt sq W sym white up low i x M fit
    obtain ⟨⟨Ω,mΩ,sΩ,neΩ,P,pr,U,zero,cont,meas,ind,law,std⟩,spec⟩ := data bt sq
    have hn : 1 ≤ n := by omega
    have cov u := (spec u).1.trans_eq (horizonMatrix_form T ν G.root n u).symm
    have allCross := cross a ha weak n hn (splices_of_stages T ν n sp) W sym white cov up low
      Ω P U zero cont meas ind law std
    have atScale j idx (hi : idx ≤ j+1) := allCross b j idx hi (bR.trans (bk j)) A i x M fit
    constructor
    · constructor
      · intro k0 near
        exact annulusBody_of_capCrossing T a ha W A J C (fail i x) n (greenScale b 0) i x M _
          J0 edge up (step8 0) k0 near (atScale 0 0 (by decide))
      · intro j _ k0 near
        exact annulusBody_of_capCrossing T a ha W A J C (fail i x) n (greenScale b j) i x M _
          J0 edge up (step8 j) k0 near (atScale j (j+1) le_rfl)
    · intro j _
      exact capClause3_of_return_crossing T a ha W up A (fail i x) n (greenScale b j) i x M _ J C K
        J0 edge (greenScale_pos b j) (step j) fit hC hK (small _ (rad j)) credit (atScale j (j+1) le_rfl)

#print axioms annulusBody_of_capCrossing
#print axioms greenBound_of_recorded_crossings
end ORRW.Theorem11.Coupling
