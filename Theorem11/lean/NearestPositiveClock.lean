import NearestClockGeometry
import NearestClockMoments
import ClockMomentLimit
import NearestClockCovariance

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical Topology Matrix
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.JumpClockTimeChange ORRW.ClippedJumpClock ORRW.BrownianCovarianceContinuity
open ORRW.Theorem11.Coupling ORRW.Theorem11.ProposalArrays ORRW.Theorem11.PathMaximum ORRW.Theorem11.JumpClock
variable {d : ℕ} [NeZero d]
local instance (H : ℝ) : MeasurableSpace C(Interval H, Fin d → ℝ) := borel _
local instance (H : ℝ) : BorelSpace C(Interval H, Fin d → ℝ) := ⟨rfl⟩

private theorem unit_clock {E K : Type*} [AddCommGroup E] [MeasurableSpace K] (T : Table E Unit K)
    (ν : Measure (Rows Unit K)) [IsProbabilityMeasure ν] (v : ℝ) (pos : 0<v)
    (lim : ∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ => ν)), Tendsto
      (fun n : ℕ => countAt T () (fun k z => z k) n ω/n) atTop (𝓝 v)) : CommonJumpRate T ν v := by
  refine ⟨pos,lim.mono ?_⟩
  intro ω hw o
  cases o
  let X := fun (k : ℕ) (z : ℕ → Rows Unit K) => z k
  have path : ClockPath (fun n => countAt T () X n ω) v :=
    ⟨countAt_zero T () X ω,fun n => countAt_mono T () X n ω,fun n => countAt_step T () X n ω,hw,pos⟩
  exact ⟨hw,path.uniform⟩

/-- Removing the unused half of the proposal labels doubles the deterministic
clock rate. The same rate controls the inverse clock locally uniformly. -/
theorem signed_clock_of_periodic (W : Matrix (Fin d) (Fin d) ℝ)
    (inv : IsUnit W.det) (C Cv Kc : ℝ) (C0 : 0≤C) (cv : 0<Cv) (kc : 0≤Kc+1) (R₀ : ℕ) :
    let Γ := directionGraph (cellEmbedding d) (cellEmbedding_injective d)
    letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
    let S := changeCoordinates W Γ.table
    ∃ a₀ : ℝ≥0∞, 2⁻¹≤a₀ ∧ a₀<1 ∧ ∀ a (ha : a≤1), a₀≤a →
      (∀ n, GreenBound S a ha C n) → (∀ R ≥ R₀, ChildData S a ha Cv (Pstar d) Kc R) →
      ∃ θ : ℝ, 0<θ ∧ θ≤1/2 ∧ CommonJumpRate Γ.table (tickLaw Unit (Fin (2*Γ.Δ)) a ha) θ ∧
        CommonJumpRate (latticeTable d) (tickLaw Unit (Dir d) a ha) (2*θ) := by
  intro Γ
  letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
  intro S
  obtain ⟨geom⟩ := direction_clock_geometry (cellEmbedding d) (cellEmbedding_injective d)
  obtain ⟨c,half,lt,go⟩ := periodic_clock_splice_of_child Γ geom (direction_graph_lattice d)
    (Nat.pos_of_ne_zero (NeZero.ne d)) W inv C Cv Kc C0 cv kc R₀
  refine ⟨c,half,lt,?_⟩
  intro a ha low green child
  obtain ⟨_,A,A0,sp⟩ := go a ha low green child
  rw [Subsingleton.elim geom.root ()] at sp
  let ν := tickLaw Unit (Fin (2*Γ.Δ)) a ha
  let X := fun (k : ℕ) (v : ℕ → Rows Unit (Fin (2*Γ.Δ))) => v k
  obtain ⟨θ,D,D0,hm,hv,lim⟩ := jump_clock_limit (T := Γ.table) (ν := ν) (o := ())
    (P := Measure.infinitePi (fun _ : ℕ => ν)) (X := X) A A0 sp (fun j => measurable_pi_apply j) (coordinate_law ν)
  obtain ⟨lo,hi⟩ := rate_bounds_of_expansion Γ.table Γ.positiveRate a ha () θ D hm
  have ap : 0<a := lt_of_lt_of_le (by norm_num : (0:ℝ≥0∞)<2⁻¹) (half.trans low)
  have apos := ENNReal.toReal_pos ap.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top ha)
  have θ0 : 0<θ := lt_of_lt_of_le (div_pos apos (Nat.cast_pos.mpr Fintype.card_pos)) lo
  have sl := clock_limit_of_moment (latticeTable d) a ha (2*θ) (4*(D+D^2)) (by positivity) (fun n => by
    have cmp := signed_clockMoment_of_periodic (cellEmbedding d) (cellEmbedding_injective d) a ha n (n*(2*θ))
    have m := clockMoment_linear Γ.table a ha θ D D0 hm hv (2*n)
    push_cast at m
    rw [show (2:ℝ)*n*θ=n*(2*θ) by ring] at m
    exact cmp.trans ((mul_le_mul_of_nonneg_left m (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)))
  exact ⟨θ,θ0,hi,unit_clock Γ.table ν θ θ0 lim,
    unit_clock (latticeTable d) (tickLaw Unit (Dir d) a ha) (2*θ) (mul_pos (by norm_num) θ0) sl⟩

/-- A common controller/Green cutoff gives the finite-time variance error and
the signed clock law. A proposal FCLT then identifies the genuine-jump covariance. -/
theorem nearest_variance_and_clock (W : Matrix (Fin d) (Fin d) ℝ)
    (inv : IsUnit W.det) (G Cv Kc : ℝ) (g0 : 0 ≤ G) (cv : 0 < Cv) (kk : 0 ≤ Kc+1) (R₀ : ℕ) :
    let Γ := directionGraph (cellEmbedding d) (cellEmbedding_injective d)
    letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
    let S := changeCoordinates W Γ.table
    ∃ (a₀ : ℝ≥0∞) (D : ℝ), 2⁻¹≤a₀ ∧ a₀<1 ∧ 0≤D ∧
    ∀ (a : ℝ≥0∞) (ha : a≤1), a₀≤a →
      (∀ n, GreenBound S a ha G n) → (∀ R ≥ R₀, ChildData S a ha Cv (Pstar d) Kc R) →
      ∃ q θ : ℝ, 0<θ ∧ θ≤1 ∧ CommonJumpRate (latticeTable d) (tickLaw Unit (Dir d) a ha) θ ∧
        0.9/d≤q ∧ q≤1.1/d ∧ (a=1 → q=1/(d:ℝ)) ∧
        (∀ (n : ℕ) (i : Fin d), 1≤n → |variance d a ha n i-n*q|≤D*(n:ℝ)^(0.56:ℝ)) ∧
        ∀ (H : ℝ) (hH : 0<H) (fit : 1/θ<H) (V : Matrix (Fin d) (Fin d) ℝ) (_ : V.PosSemidef)
          (hθ : 0<θ),
          Tendsto (signedProposalPolygonLaw a ha H) atTop (𝓝 (jumpBrownianLaw H hH V)) →
          Tendsto (jumpPolygonLaw a ha) atTop (𝓝 (clockBrownianLaw H θ hH hθ fit.le V)) ∧ θ⁻¹ • V=q • 1 := by
  intro Γ
  letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
  intro S
  obtain ⟨p,D,half,lt,D0,var⟩ := nearest_variance_identifies_clock_covariance W inv G Cv Kc g0 cv kk R₀
  obtain ⟨u,_,hu,rate⟩ := signed_clock_of_periodic W inv G Cv Kc g0 cv kk R₀
  refine ⟨max p u,D,half.trans (le_max_left ..),max_lt lt hu,D0,?_⟩
  intro a ha weak green child
  obtain ⟨q,l,h,one,err,conv⟩ := var a ha ((le_max_left ..).trans weak) green child
  obtain ⟨t,_,hi,_,signed⟩ := rate a ha ((le_max_right ..).trans weak) green child
  refine ⟨q,2*t,signed.1,by linarith,signed,l,h,one,err,?_⟩
  intro H hH fit V psd hθ
  exact conv H (2*t) hH hθ fit V psd (signed.2.mono fun _ h => (h ()).1)

#print axioms signed_clock_of_periodic
#print axioms nearest_variance_and_clock
end ORRW.FreshLatticeSymmetry.NN
