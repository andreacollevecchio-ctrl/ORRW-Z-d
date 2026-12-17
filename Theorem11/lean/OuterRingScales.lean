import OuterUniformRing

open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
namespace OuterEntrance
variable {d : ℕ} {I L F : Type*}

theorem ringBudget_eventually (hd : 1 ≤ d) (J Jstar Q K L D B C x : ℝ)
    (hJ : 0 ≤ J) (hj : 0 ≤ Jstar) (hq : 1 ≤ Q) (hl : 0 ≤ L) (hx : 0 < x) :
    ∃ Bp : ℝ, 0 ≤ Bp ∧ ∀ᶠ R : ℕ in atTop, ∀ f : FineData d, f.sc.R = R →
      RingRange f Jstar Q K L D B C x → ∀ c : Cell d, RingBudget f c J Jstar Q Bp ∧
      (f.sc.t+f.sc.ξ)*f.sc.R + J ≤ 4*(f.sc.R:ℝ) := by
  obtain ⟨Bp,hp,cost⟩ := uniform_ring_cost hd Jstar Q K L D B C x hj hx
  refine ⟨Bp,hp,?_⟩
  have logs := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ring_radius_eventually hd Q 1 (by linarith) one_pos,
    ring_radius_eventually hd (1+L) x (by linarith) hx, ring_window_eventually hd J hJ,
    logs.eventually_ge_atTop 1, eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop J] with R q l win logR one big
  intro f eq h c
  subst R
  rw [← h.fine] at q l
  change (1+J)*(hScale (rScale d f.sc.R):ℝ) ≤ (rScale d f.sc.R:ℝ)/400 at win
  rw [← h.fine] at win
  have oneR : (1:ℝ) ≤ f.sc.R := by exact_mod_cast one
  have rp := zero_lt_one.trans_le oneR
  have rone : (1:ℝ) ≤ f.sc.r := by rw [h.fine]; exact one_le_rScale hd oneR
  have rpos := zero_lt_one.trans_le rone
  have rs : (f.sc.r:ℝ) ≤ f.coarse :=
    le_of_mul_le_mul_left (le_trans (by simpa using q : Q*(f.sc.r:ℝ) ≤ f.sc.R) h.scale)
      (by linarith : 0 < Q)
  have upper : (f.coarse:ℝ) ≤ f.sc.R := by exact_mod_cast h.upper
  have low : (rScale d f.sc.R)^2 ≤ f.sc.r^2 := by rw [h.fine]
  have width := ringWidth_eq f c low h.upper
  have small : (ringWidth f c:ℝ)*J ≤ (f.sc.r:ℝ)/400 := by
    rw [width]
    linarith only [win,Nat.cast_nonneg (α:=ℝ) (hScale f.sc.r)]
  have lfit := l.trans (mul_le_mul_of_nonneg_right h.gap rp.le)
  have wfit : (ringWidth f c:ℝ)*J ≤ f.sc.ξ*f.sc.R := by
    linarith only [small,lfit,rpos,mul_nonneg hl rpos.le]
  have parent : (f.sc.t+f.sc.ξ)*f.sc.R + J ≤ 4*(f.sc.R:ℝ) := by
    linarith only [mul_le_mul_of_nonneg_right h.outer rp.le, show J ≤ (f.sc.R:ℝ) from big]
  have xp := hx.trans_le h.gap
  have relaxed (s : ℕ) (hs : (1:ℝ) ≤ s) : (3/4:ℝ) ≤ relaxedFraction s := by
    unfold relaxedFraction
    linarith [div_nonneg zero_le_one (Real.log_nonneg hs)]
  obtain ⟨fine,coarse⟩ := cost f h
  refine ⟨⟨?_,h.card,h.k.1,h.band.1,h.count.1,logR,rp,mul_pos h.smooth.1 rpos,xp,h.shell,
    ?_,hq,h.scale,low,fine,coarse⟩,parent⟩
  · refine ⟨hJ,rpos,by exact_mod_cast rs,xp.le,h.l.1,
      mul_nonneg h.k.1 (Real.log_nonneg oneR),
      mul_le_mul_of_nonneg_left (Real.log_le_log rpos (rs.trans upper)) h.k.1,
      mul_le_mul_of_nonneg_left (Real.log_le_log (rpos.trans_le rs) upper) h.k.1,
      hScale_pos rpos, hScale_pos (zero_lt_one.trans_le (one_le_rScale hd (rone.trans rs))),
      relaxed _ rone,relaxed _ (rone.trans rs),?_,?_,wfit,small,?_⟩
    · rw [width] at small
      linarith only [small,rpos]
    · linarith only [parent,mul_pos xp rp]
    · intro u hu
      linarith only [h.centres u hu,lfit,mul_le_mul_of_nonneg_right h.l.2 rpos.le,rpos]
  · rw [width]
    linarith only [win,rpos,mul_nonneg hJ (Nat.cast_nonneg (α:=ℝ) (hScale f.sc.r))]

/-- One cutoff and one scale threshold. The conclusion includes both the weak
discrepancy bound and its stopped Brownian consumer for the narrow region. -/
theorem comparison_uniform_ring [Fintype I] [Fintype L] [Nonempty L] [Fintype F]
    [MeasurableSpace L] [MeasurableSingletonClass L]
    (hd : 1 ≤ d) {T : Table (Cell d) I L} (G : Geometry F T)
    (noLoop : ∀ i l, T i l ≠ some (0,i))
    (holdHalf : ∀ i, (1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l = none})
    (step : ∀ row s, ‖(tick T row s).1-s.1‖ ≤ G.step)
    (e : Cell d ≃L[ℝ] Cell d) (lat : TableInLattice T e)
    (Jstar Q Kmax Lmax Dmax Bmax Cmax xmin : ℝ)
    (hj : 0 ≤ Jstar) (hq : 1 ≤ Q) (hl : 0 ≤ Lmax) (hx : 0 < xmin)
    (Cv Kc Cg : ℝ) (hCv : 0 < Cv) (hK : 0 ≤ Kc+1) (hCg : 0 ≤ Cg)
    (R0 : ℕ) :
    ∃ a₁ : ℝ, 1/2 ≤ a₁ ∧ a₁ < 1 ∧ ∃ Rmin : ℕ,
    ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₁ ≤ a.toReal →
    ∀ (cfg : FineData d) (i : I) (N : ℕ) (c : Cell d) (C : Conc (Cell d))
      (P : CoverPolicy T i cfg.sc.R N c C),
    let R := cfg.sc.R
    let ν := tickLaw I L a ha
    let region := excRegion cfg.centres cfg.sc.t cfg.sc.ξ cfg.sc.r R
    Rmin ≤ R → RingRange cfg Jstar Q Kmax Lmax Dmax Bmax Cmax xmin →
    (∀ x, (∃ v : Fin d → ℤ, e.symm x = latticePoint v) → x ∈ cfg.lattice) →
    (∀ j ≥ R0, j < R → ChildData T a ha Cv (Pstar d) Kc j) →
    (∀ j ≤ 4*R^2, SpliceStage T ν j ∧ GreenBound T a ha Cg j) →
    (∀ u : Cell d, 0.9 * ‖u‖ ^ 2 ≤ (horizonForm T ν G.root (4*R^2) u : ℝ) ∧
      (horizonForm T ν G.root (4*R^2) u : ℝ) ≤ 1.1 * ‖u‖ ^ 2) →
    PolicyOffsetRetryWeak T i R N c C P ν (clock P cfg) region cfg.sc.r ∧
    ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (B : OccupationBrownian d Ξ),
      StoppedOccupationComparison (words ν (N+1+(hScale (R:ℝ)+1)))
        (fun s w => policyHist R w s) (policyPath T i R N c C P)
        (clock P cfg) region cfg.sc.r R B := by
  obtain ⟨Bp,hBp,ev⟩ := ringBudget_eventually hd G.step Jstar Q Kmax Lmax Dmax Bmax Cmax xmin
    G.step_nonneg hj hq hl hx
  obtain ⟨R₁,scales⟩ := eventually_atTop.mp ev
  obtain ⟨a₁,half,lt,R₂,comp⟩ := comparison_of_ring_budget hd G noLoop holdHalf step e lat
    Bp Cv Kc Cg hBp hCv hK hCg R0
  refine ⟨a₁,half,lt,max R₁ R₂,?_⟩
  intro a ha low cfg i N c C P R ν region large h
  obtain ⟨budget,parent⟩ := scales R ((le_max_left ..).trans large) cfg rfl h c
  exact comp a ha low cfg i N c C P Jstar Q ((le_max_right ..).trans large)
    h.upper budget parent

end OuterEntrance
end ORRW.Theorem11.Coupling
