import PeriodicVertexHalfLineLimit
import NearestDiffusivity

/-! # The nearest-neighbour genuine-jump half-line limit and second-moment rate -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal Topology Matrix
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11.Coupling ORRW.Theorem11.ProposalArrays ORRW.Theorem11.PathMaximum
open ORRW.ClippedJumpClock ORRW.JumpClockTimeChange
variable {d : ℕ} [NeZero d]
local instance : MeasurableSpace (HalfLine.Path (Fin d → ℝ)) := borel _
local instance : BorelSpace (HalfLine.Path (Fin d → ℝ)) := ⟨rfl⟩
local instance (H : ℝ) : MeasurableSpace C(Interval H, Fin d → ℝ) := borel _
local instance (H : ℝ) : BorelSpace C(Interval H, Fin d → ℝ) := ⟨rfl⟩

/-- The half-line polygon of the signed genuine walk used in the moment integral. -/
noncomputable def signedJumpHalfPath (d n : ℕ) [NeZero d] (ω : Stream d) :
    HalfLine.Path (Fin d → ℝ) :=
  HalfLine.polygon (Real.sqrt n)⁻¹ n (fun k => W d k ω)

theorem measurable_signedJumpHalfPath (n : ℕ) : Measurable (signedJumpHalfPath d n) := by
  apply HalfLine.measurable_of_restrictions
  intro H
  have eq : HalfLine.restrict (E := Fin d → ℝ) (H + 1 : ℕ) ∘ signedJumpHalfPath d n =
      fun ω => polygon (H+1 : ℕ) (ORRW.ClippedJumpClock.scale n) n (fun k => W d k ω) :=
    funext (fun _ => HalfLine.restrict_polygon _ _ _ _)
  rw [eq]
  exact measurable_polygon (fun k => measurable_W (d := d) k) _ n

noncomputable def signedJumpHalfLaw (a : ℝ≥0∞) (ha : a ≤ 1) (n : ℕ) :
    ProbabilityMeasure (HalfLine.Path (Fin d → ℝ)) :=
  HalfLine.pathLaw (law d a ha) (signedJumpHalfPath d n) (measurable_signedJumpHalfPath n)

theorem restrict_signedJumpHalfLaw (a : ℝ≥0∞) (ha : a ≤ 1) (n : ℕ) (H : ℝ) :
    HalfLine.restrictLaw H (signedJumpHalfLaw (d := d) a ha n) = signedJumpPolygonLawOn a ha H n :=
  HalfLine.restrict_pathLaw (law d a ha) _ (measurable_signedJumpHalfPath n) H _
    (measurable_polygon (fun k => measurable_W (d := d) k) H n)
    (fun _ => HalfLine.restrict_polygon _ _ _ _)

/-- One cutoff and dimension-dependent error constant for the marked Green estimate,
transience, both realizations of the scalar half-line limit and the second moment. -/
theorem nearest_green_and_genuine_halfLine_of_child_induction (d : ℕ) (hd : 4 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    nearestChildInduction d →
    let Γ := directionGraph (cellEmbedding d) (cellEmbedding_injective d)
    letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
    ∃ (aG K D : ℝ), 0 < aG ∧ aG < 1 ∧ 0 < K ∧ 0 ≤ D ∧ ∀ a : ℝ, aG ≤ a → ∀ ha : a ≤ 1,
      let α := ENNReal.ofReal a
      let hα : α ≤ 1 := by simpa [α] using ENNReal.ofReal_le_ofReal ha
      let ν := tickLaw Unit (Fin (2*Γ.Δ)) α hα
      let μ := Measure.infinitePi (fun _ : ℕ => ν)
      (∀ (v : Cell d × Unit) (M : Marks (Cell d) Unit) x,
        (∑' k, μ {ω | (markedJumpVertex Γ.table v M ω k).1=x}) ≤
          ENNReal.ofReal ((a^M.card)⁻¹*K/(1+‖x-v.1‖)^2)) ∧
      (∀ v M, ∀ᵐ ω ∂μ, ∀ z, {k | markedJumpVertex Γ.table v M ω k=z}.Finite) ∧
      ∃ σ : ℝ, 0 < σ ∧ 0.9/d ≤ σ^2 ∧ σ^2 ≤ 1.1/d ∧ (a=1 → σ^2=1/(d:ℝ)) ∧
        (σ^2 • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef ∧
        (∀ n : ℕ, 1 ≤ n → ∀ j : Fin d,
          |(∫ ω, (W d n ω j)^2 ∂law d α hα) - n*σ^2| ≤ D*(n:ℝ)^(0.56:ℝ)) ∧
        (∀ v, Tendsto (vertexJumpHalfLaw Γ.table v ν) atTop (𝓝 (jumpBrownianHalfLaw (σ^2 • 1)))) ∧
        Tendsto (signedJumpHalfLaw (d := d) α hα) atTop (𝓝 (jumpBrownianHalfLaw (σ^2 • 1))) := by
  letI : NeZero d := ⟨by omega⟩
  intro child Γ
  letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
  obtain ⟨c,K,D,half,lt,K0,D0,go⟩ := nearest_scalar_variance_and_compact_limits hd child
  have fin := ne_top_of_le_ne_top ENNReal.one_ne_top lt.le
  have pos := ENNReal.toReal_pos ((by norm_num : (0:ℝ≥0∞)<2⁻¹).trans_le half).ne' fin
  refine ⟨c.toReal,K,D,pos,?_,K0,D0,?_⟩
  · simpa using (ENNReal.toReal_lt_toReal fin ENNReal.one_ne_top).mpr lt
  intro a low ha α hα ν μ
  have close : c ≤ α := by
    rw [← ENNReal.ofReal_toReal fin]
    exact ENNReal.ofReal_le_ofReal low
  obtain ⟨green,transient,q,θ,_,_,_,_,lo,hi,one,err,V,_,_,_,limits⟩ := go α hα close
  have qpos : 0 < q := (div_pos (by norm_num : (0:ℝ)<0.9)
    (Nat.cast_pos.mpr (by omega : 0<d))).trans_le lo
  refine ⟨?_,transient,Real.sqrt q,Real.sqrt_pos.mpr qpos,?_⟩
  · simpa only [α, ENNReal.toReal_ofReal (pos.le.trans low)] using green
  rw [Real.sq_sqrt qpos.le]
  refine ⟨lo,hi,fun eq => one (by simp [α,eq]),?_,fun n hn j => err n j hn,?_,?_⟩
  · simpa only [inv_inv] using jump_covariance_posdef (1 : Matrix (Fin d) (Fin d) ℝ)
      Matrix.PosDef.one q⁻¹ (inv_pos.mpr qpos)
  · intro v
    apply HalfLine.tendsto_of_restriction_laws
    intro N
    have hN : (0 : ℝ) < (N+1 : ℕ) := by positivity
    simpa only [restrict_vertexJumpHalfLaw, vertexJumpPolygonLaw_eq,
      restrict_jumpBrownianHalfLaw _ _ hN, jumpBrownianLaw, scalar_brownian_root q qpos.le]
      using (limits (N+1 : ℕ) hN).2.2.1
  · apply HalfLine.tendsto_of_restriction_laws
    intro N
    have hN : (0 : ℝ) < (N+1 : ℕ) := by positivity
    simpa only [restrict_signedJumpHalfLaw, restrict_jumpBrownianHalfLaw _ _ hN,
      jumpBrownianLaw, scalar_brownian_root q qpos.le] using (limits (N+1 : ℕ) hN).2.2.2

end ORRW.FreshLatticeSymmetry.NN
