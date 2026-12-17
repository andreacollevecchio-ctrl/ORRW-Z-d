import ProposalCovarianceLaw
import ProposalPolygonMarginal
import ProposalGaussianMarginal

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal NNReal Topology Matrix InnerProductSpace
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization GridCoupling ORRW.ClippedJumpClock ORRW.JumpClockTimeChange
open ORRW.BrownianPathLaw ORRW.BrownianCovarianceContinuity ORRW.FreshLatticeSymmetry.NN
variable {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L] [Fintype F]
  [MeasurableSpace L] [MeasurableSingletonClass L] {T : Table (Cell d) I L}
local notation "Paths" H:arg => C(Interval H, Fin d → ℝ)
local instance (H : ℝ) : MeasurableSpace (Paths H) := borel _
local instance (H : ℝ) : BorelSpace (Paths H) := ⟨rfl⟩

local instance (H : ℝ) : MeasurableSpace C(Interval H, Eu d) := borel _
local instance (H : ℝ) : BorelSpace C(Interval H, Eu d) := ⟨rfl⟩

/-- At each sufficiently large diffusive horizon, a coupling of two
concrete compact-path laws, with their original uniform error budget. -/
theorem concrete_proposal_path_coupling (G : Geometry F T) (H : ℝ) (hH : 0<H) :
    ∀ᶠ n : ℕ in atTop, ∀ a ha, 2⁻¹≤a →
    let m := ⌈(n:ℝ)*H⌉₊
    let ν := tickLaw I L a ha
    Splices T ν m → ∀ i : I,
    ∃ π : Measure (Paths H × Paths H), IsProbabilityMeasure π ∧
      π.map Prod.fst = (jumpBrownianLaw H hH (horizonMatrix T ν G.root m) : Measure _) ∧
      π.map Prod.snd = (proposalPolygonLaw T i ν H n : Measure _) ∧
      π.real {p | (m:ℝ)^(0.49:ℝ)/Real.sqrt n < dist p.1 p.2} ≤ (m:ℝ)^(-(15:ℝ)) := by
  obtain ⟨m0,cp⟩ := coupledBrownianPath G
  filter_upwards [(ceil_tendsto hH).eventually_ge_atTop m0,eventually_ge_atTop (1:ℕ)] with n large hn
  intro a ha half m ν splice i
  obtain ⟨Ω,ms,sb,ne,P,pr,U,uz,uc,um,ui,ug⟩ := Levy.standardRealizationAt_all I L m
  letI := ms
  letI := sb
  letI := ne
  letI := pr
  obtain ⟨τ,prob,word,_,bz,bc,bm,bi,bg,tail⟩ := cp m large a ha half m le_rfl splice Ω P U uz uc um ui ug
  letI := prob
  let S := (Fin (gridCount m) → Cell d × Cell d) × (Fin m → Rows I L)
  let B := fun t (z : S × Ω) => weightedPath (words ν m) (centeredWord T ν G.root m) U t z.2
  let X := fun t (z : S × Ω) => scale n • B ((n:ℝ)*t) z
  have xc (z) : Continuous fun t => X t z :=
    continuous_const.smul ((bc z).comp (continuous_const.mul continuous_id))
  let b := coordsPath H ∘ restrictProcess H X xc
  let y := fun z : S × Ω => wordPolygon T i H n z.1.2
  have mb : Measurable b := (continuous_coordsPath H).measurable.comp
    (measurable_restrictProcess hH X xc fun t => measurable_const.smul (bm _))
  have mw : Measurable (@wordPolygon d I L T i H n m) := measurable_of_finite _
  have my : Measurable y := mw.comp word.measurable
  let pair := fun z : S × Ω => (b z,y z)
  have mpair : Measurable pair := mb.prodMk my
  refine ⟨τ.map pair,isProbabilityMeasure_map mpair.aemeasurable,?_,?_,?_⟩
  · rw [Measure.map_map measurable_fst mpair]
    exact scaledProcessLaw τ hH n hn B bc bm bz bi _ bg _ (horizonMatrix_psd T ν G.root m)
      (horizonMatrix_form T ν G.root m)
  · rw [Measure.map_map measurable_snd mpair]
    change τ.map (wordPolygon T i H n ∘ fun z : S × Ω => z.1.2) = _
    rw [← Measure.map_map mw word.measurable,word.map_eq,wordPolygon_law]
  · have mset : MeasurableSet {p : Paths H × Paths H | (m:ℝ)^(0.49:ℝ)/Real.sqrt n < dist p.1 p.2} :=
      measurableSet_lt measurable_const (measurable_fst.dist measurable_snd)
    rw [measureReal_def,Measure.map_apply mpair mset]
    refine (measureReal_mono (μ := τ) ?_).trans (tail i)
    intro z hd
    change ∃ t ∈ Icc (0:ℝ) (m:ℝ), (m:ℝ)^(0.49:ℝ) < ‖proposalPath T i z.1.2 t - B t z‖
    apply Classical.byContradiction
    intro miss
    push_neg at miss
    change (m:ℝ)^(0.49:ℝ)/Real.sqrt n < dist (b z) (y z) at hd
    apply not_le_of_gt hd
    rw [ContinuousMap.dist_le (by positivity)]
    intro t
    let s := (n:ℝ)*(t:ℝ)
    have hs : s ∈ Icc (0:ℝ) (m:ℝ) :=
      ⟨mul_nonneg (Nat.cast_nonneg _) t.2.1,(mul_le_mul_of_nonneg_left t.2.2 (Nat.cast_nonneg n)).trans (Nat.le_ceil _)⟩
    change dist (scale n • cellCoordinates d (B s z)) (wordPolygon T i H n z.1.2 t) ≤ _
    rw [wordPolygon_apply,dist_eq_norm,← smul_sub,norm_smul,scale,Real.norm_of_nonneg (by positivity : 0≤(Real.sqrt (n:ℝ))⁻¹)]
    rw [div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hvec : ‖cellCoordinates d (B s z) - cellCoordinates d (proposalPath T i z.1.2 s)‖ ≤
        ‖B s z - proposalPath T i z.1.2 s‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (fun j => PiLp.norm_apply_le _ j)
    exact hvec.trans ((norm_sub_rev _ _).le.trans (miss s hs))

end ORRW.Theorem11.Coupling
