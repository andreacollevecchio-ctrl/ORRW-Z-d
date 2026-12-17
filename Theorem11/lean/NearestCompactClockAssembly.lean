import CompactJumpLimit

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical Topology Matrix
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.JumpClockTimeChange ORRW.ClippedJumpClock ORRW.BrownianCovarianceContinuity
open ORRW.Theorem11.Coupling ORRW.Theorem11.ProposalArrays ORRW.Theorem11.PathMaximum ORRW.Theorem11.JumpClock
variable {d : ℕ} [NeZero d]
local instance (H : ℝ) : MeasurableSpace C(Interval H, Fin d → ℝ) := borel _
local instance (H : ℝ) : BorelSpace C(Interval H, Fin d → ℝ) := ⟨rfl⟩

/-- Polygonal law of the actual signed walk sampled at its genuine jumps. -/
noncomputable def signedJumpPolygonLawOn (a : ℝ≥0∞) (ha : a≤1) (T : ℝ) (n : ℕ) :
    ProbabilityMeasure C(Interval T, Fin d → ℝ) :=
  lawOf (law d a ha) (measurable_polygon (fun k => measurable_W (d := d) k) T n)

private theorem clock_polygon_on (a : ℝ≥0∞) (ha : a≤1) (T : ℝ) (n : ℕ) :
    lawOf (law d a ha) (measurable_jumpPolygon
      (measurable_tickPos (latticeTable d) () streamRow latticeEmbedding (fun _ => 0) (fun k => measurable_pi_apply k))
      (countAt_measurable (latticeTable d) () streamRow (fun k => measurable_pi_apply k)) T n) =
      signedJumpPolygonLawOn a ha T n := by
  apply Subtype.ext
  apply congrArg (fun f : Stream d → C(Interval T,Fin d → ℝ) => (law d a ha).map f)
  funext ω
  apply congrArg (polygon T (ORRW.ClippedJumpClock.scale n) n)
  funext k
  exact clock_position_eq_W ω k

/-- A single child-policy step gives Green, transience, the clock and the
finite-time variance coefficient. Given the signed proposal FCLT on a
sufficiently long interval, the limiting law of the genuine jumps on every
positive compact interval is the canonical scalar Brownian law. -/
theorem nearest_compact_conclusions_of_child_step (hd : 4≤d)
    (A Cv Kc : ℝ) (hA : 153600 ≤ A) (hAC : A ≤ Cv) (hKc : 0 ≤ Kc) (R0 : ℕ) :
    let Γ := directionGraph (cellEmbedding d) (cellEmbedding_injective d)
    letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
    (∀ W : Matrix (Fin d) (Fin d) ℝ, IsUnit W.det → ∀ C : ℝ, 0<C →
      ∃ a₁ : ℝ≥0∞, a₁<1 ∧ ∀ a (ha : a≤1), a₁≤a →
        let S := changeCoordinates W Γ.table
        let ν := tickLaw Unit (Fin (2*Γ.Δ)) a ha
        ∀ R ≥ R0, (∀ r ≥ R0, r<R → ChildData S a ha Cv (Pstar d) Kc r) →
          (∀ m≤4*R^2, SpliceStage S ν m ∧ GreenBound S a ha C m) → ChildData S a ha Cv (Pstar d) Kc R) →
    ∃ (a₀ : ℝ≥0∞) (K D : ℝ), 2⁻¹≤a₀ ∧ a₀<1 ∧ 0<K ∧ 0≤D ∧ ∀ a (ha : a≤1), a₀≤a →
      let ν := tickLaw Unit (Fin (2*Γ.Δ)) a ha
      let μ := Measure.infinitePi (fun _ : ℕ => ν)
      (∀ (v : Cell d × Unit) (H : Marks (Cell d) Unit) x,
        (∑' m, μ {ω | (markedJumpVertex Γ.table v H ω m).1=x}) ≤
          ENNReal.ofReal ((a.toReal^H.card)⁻¹*K/(1+‖x-v.1‖)^2)) ∧
      (∀ v H, ∀ᵐ ω ∂μ, ∀ z, {m | markedJumpVertex Γ.table v H ω m=z}.Finite) ∧
      ∃ q θ : ℝ, 0<θ ∧ θ≤1 ∧ CommonJumpRate Γ.table ν (θ/2) ∧
        CommonJumpRate (latticeTable d) (tickLaw Unit (Dir d) a ha) θ ∧
        0.9/d≤q ∧ q≤1.1/d ∧ (a=1 → q=1/(d:ℝ)) ∧
        (∀ (n : ℕ) (i : Fin d), 1≤n → |variance d a ha n i-n*q|≤D*(n:ℝ)^(0.56:ℝ)) ∧
        ∀ (T H : ℝ) (hT : 0<T) (hH : 0<H), max 1 T / θ < H →
          ∀ V : Matrix (Fin d) (Fin d) ℝ, V.PosSemidef →
          Tendsto (signedProposalPolygonLaw a ha H) atTop (𝓝 (jumpBrownianLaw H hH V)) →
          θ⁻¹ • V=q • 1 ∧ Tendsto (signedJumpPolygonLawOn (d := d) a ha T) atTop
            (𝓝 (linearBrownianLaw T hT (Real.sqrt q • 1))) := by
  intro Γ
  letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
  intro near
  obtain ⟨a₀,K,D,half,lt,K0,D0,go⟩ := nearest_green_clock_variance_of_child_step hd A Cv Kc hA hAC hKc R0 near
  refine ⟨a₀,K,D,half,lt,K0,D0,?_⟩
  intro a ha low ν μ
  obtain ⟨green,transient,q,θ,pos,hi,padded,signed,l,h,one,err,id⟩ := go a ha low
  refine ⟨green,transient,q,θ,pos,hi,padded,signed,l,h,one,err,?_⟩
  intro T H hT hH fit V psd ticks
  have fits := (div_le_div_of_nonneg_right (le_max_left (1:ℝ) T) pos.le).trans_lt fit
  have fitT := (div_le_div_of_nonneg_right (le_max_right (1:ℝ) T) pos.le).trans_lt fit
  have eq := (id H hH pos fits V psd ticks).2
  have all := compact_jump_limit_of_common_rate (latticeTable d) () latticeEmbedding (fun _ => 0)
    (tickLaw Unit (Dir d) a ha) θ signed T H hT fitT V psd ticks
  have q0 : 0≤q := le_trans (by positivity) l
  refine ⟨eq,?_⟩
  have normalized := all.congr (clock_polygon_on a ha T)
  simpa only [eq,jumpBrownianLaw,scalar_brownian_root q q0] using normalized

#print axioms nearest_compact_conclusions_of_child_step
end ORRW.FreshLatticeSymmetry.NN
