import ExcursionExactTrials
open Set MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling
namespace OuterEntrance
variable {d : ℕ} {Ω H Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [Fintype Ω] [MeasurableSingletonClass Ω]

/-- A catalogue may increase the threshold to a common value. The stopping
time is held fixed on both sides of the inclusion. -/
theorem occBad_mono_clog {Ω : Type*} (F : FineData d) (Y : Ω → ℕ → Cell d)
    (τ : Ω → ℕ) (K : ℝ) (hk : K ≤ F.sc.Clog) (hlog : 0 ≤ Real.log F.sc.R) :
    occBadSet F.sc F.centres Y τ ⊆ occBadSet
      ⟨F.sc.t,F.sc.ξ,F.sc.L,F.sc.D,K,F.sc.r,F.sc.R⟩ F.centres Y τ := by
  intro w h
  rcases h with ⟨p,hp,h⟩|h
  · exact Or.inl ⟨p,hp,(mul_le_mul_of_nonneg_right hk hlog).trans_lt h⟩
  · exact Or.inr ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hk (sq_nonneg _)) hlog).trans_lt h)

set_option maxHeartbeats 1200000 in
/-- The actual excursion budget and resets for any chronological decomposition.
The global telescope uses a single count for all poles. -/
theorem occupation_of_chronological
    (F : FineData d) (μ : Measure Ω) [IsProbabilityMeasure μ] (hist : ℕ → Ω → H)
    (Y : Ω → ℕ → Cell d) (T : Ω → ℕ) (B : OccupationBrownian d Ξ)
    (hd : HistData hist Y T) (hd4 : 4 ≤ d) (J m0 : ℕ) (bound : F.centres.card ≤ J)
    (hξ : 0 < F.sc.ξ) (hξ1 : F.sc.ξ ≤ 1) (hR0 : tubeR0 d F.sc.t F.sc.ξ ≤ F.sc.R)
    (hP : HoleParams d J F.sc.L F.sc.r F.sc.R m0 (tubeP d F.sc.t F.sc.ξ))
    (hε : ((2 * F.sc.R ^ 2 : ℕ) : ℝ) ^ (0.492 : ℝ) ≤ F.sc.ξ * F.sc.R / 8)
    (a A C₀ κ lam Ke Kb Pexp : ℝ) (poles : Finset (Cell d))
    (eq : lemmaClog a Kb ≤ F.sc.Clog)
    (S : LemmaScalars F.sc.r F.sc.R F.sc.t F.sc.ξ F.sc.L F.sc.D a A C₀ 6
      (2+Real.log (18/F.sc.ξ)) κ lam Ke Kb Pexp poles)
    (near : ∀ p ∈ poles, ‖p‖ ≤ (F.sc.t-F.sc.ξ/2)*F.sc.R)
    (budget : κ ≤ tubeP d F.sc.t F.sc.ξ / 2)
    (cmp : StoppedOccupationComparison μ hist Y T (trialRegion F) F.sc.r F.sc.R B)
    (cap : ∀ w, (occBall Y T F.sc.R w : ℝ) ≤ (F.sc.R:ℝ)^2*(C₀*Real.log F.sc.R))
    (far : ∀ p ∈ poles, ∀ w s, returnsAt (entrySet F) (exitRadius F) Y T w s →
      F.sc.ξ*F.sc.R/3 ≤ dist (Y w s) p)
    (blocks : ChronologicalBlocks F μ hist Y T B a κ poles) :
    μ.real (occBadSet F.sc F.centres Y T) ≤ (F.sc.R:ℝ)^(-A) := by
  obtain ⟨exc,_,score⟩ := exact_excursions F μ hist Y T B hd hd4 J m0 bound hξ hξ1 hR0
    hP hε κ budget cmp
  let reg := entrySet F
  let rad := exitRadius F
  let N := excCount reg rad Y T
  let visits := fun j w => (excVisits reg rad Y T F.sc.R j w : ℝ)
  let cut := fun p w j => returnsAt reg rad Y T w ((blocks.trials p).start (j+1) w)
  have paid (n w) (h : n < N w) :
      (F.sc.R:ℝ)^2*(∑ j ∈ Finset.range n, exc.score j w) ≤
        (∑ j ∈ Finset.range n, visits j w)+2*(F.sc.R:ℝ)^2 := by
    rw [score]
    exact excPaid reg rad Y T F.sc.R n w h
  have geom (p) (hp : p ∈ poles) (n w) (hn : n < (blocks.pieces p w).count) :
      let φ := fun j => Real.log (smoothRadius (F.sc.D*F.sc.r) p ((blocks.pieces p w).centre j))
      φ n - φ 0 ≤ 6*Real.log F.sc.R ∧
      (∀ j < n, (blocks.trials p).score j w ≤ φ (j+1) - φ j +
         if cut p w j then 2+Real.log (18/F.sc.ξ) else 0) ∧
      ((Finset.range n).filter (cut p w)).card ≤ N w + 1 := by
    intro φ
    let start := fun j => (blocks.trials p).start j w
    have ctr (j) (hj : j ≤ n) : (blocks.pieces p w).centre j = Y w (start j) :=
      blocks.centre p hp w j (hj.trans_lt hn)
    have sz : (F.sc.t+F.sc.ξ/2)*F.sc.R ≤ 3*(F.sc.R:ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [S.outer]) (Nat.cast_nonneg _)
    have pi : ‖p‖ ≤ 2*(F.sc.R:ℝ) :=
      (near p hp).trans (mul_le_mul_of_nonneg_right (by linarith [S.outer]) (Nat.cast_nonneg _))
    have inside (j) (hj : j ≤ n) : ‖Y w (start j)‖ ≤ 3*(F.sc.R:ℝ) := by
      rw [← ctr j hj]
      exact (blocks.inside p hp w j (hj.trans_lt hn)).trans sz
    have result := radial_account reg rad Y T w p _ F.sc.R F.sc.ξ S.scale.1 S.scale.2
      S.logOne hξ pi (far p hp w) start (fun j => (blocks.trials p).score j w) n
      (fun j hj => blocks.strict p hp w j (by omega)) inside
      (fun j => (blocks.trials p).size j w)
      (fun j hj h => by
        rw [← ctr _ hj,← ctr j hj.le]
        exact blocks.ordinary p hp w j (by omega) h)
    refine ⟨?_,?_,result.2.2⟩
    · unfold φ
      rw [ctr n le_rfl,ctr 0 (by omega)]
      exact result.1
    · intro j hj
      unfold φ
      rw [ctr (j+1) hj,ctr j hj.le]
      exact result.2.1 j hj
  have h := (lemma35 μ hist Y T B F.sc.r F.sc.R F.sc.t F.sc.ξ F.sc.L F.sc.D a A C₀
    6 (2+Real.log (18/F.sc.ξ)) κ lam Ke Kb Pexp F.centres poles S.Rtwo S.logOne S.scale
    S.inner S.outer S.tp S.a0 S.C0 S.β0 S.kp S.lp S.ls S.margin S.ep S.bp S.ce S.cb
    S.card S.net cmp exc blocks.trials N blocks.pieces visits paid
    (excParentCap reg rad Y T F.sc.R _ cap) cut geom).weighted
  change μ.real (occBadSet ⟨F.sc.t,F.sc.ξ,F.sc.L,F.sc.D,lemmaClog a Kb,F.sc.r,F.sc.R⟩
    F.centres Y T) ≤ _ at h
  exact (measureReal_mono (occBad_mono_clog F Y T _ eq (by linarith [S.logOne]))).trans h

end OuterEntrance
end ORRW.Theorem11.Coupling
