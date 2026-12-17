import ManuscriptPathLaw

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal Topology Matrix

namespace ORRW.Theorem11
open Coupling JumpClock ProposalArrays PathMaximum
open ORRW.ManuscriptGeometry ORRW.FreshLatticeSymmetry.NN
open ORRW.ControllerWindowPredicates ORRW.ClippedJumpClock ORRW.JumpClockTimeChange

local instance (d : ℕ) : MeasurableSpace (HalfLine.Path (Fin d → ℝ)) := borel _
local instance (d : ℕ) : BorelSpace (HalfLine.Path (Fin d → ℝ)) := ⟨rfl⟩

universe u v

/-- Theorem 1.1 of ORRW.tex (label main). The periodic assertion uses
absolute integer cells and initial marks. It identifies every path probability
with the successive normalized weights. The nearest-neighbour assertion
chooses the Green, covariance and error constants together and gives the
same limiting covariance for both realizations of the genuine jumps. -/
theorem main (d : ℕ) (hd : 4 ≤ d) :
    (∀ (I : Type u) (F : Type v) [Fintype I] [Nonempty I] [Fintype F]
      (G : ManuscriptGraph d I), SymmetryFamily G F →
      let Γ := G.periodic (by omega)
      letI : NeZero (2*Γ.Δ) := ⟨G.padded_nonzero (by omega)⟩
      ∃ (aG K : ℝ), 0 < aG ∧ aG < 1 ∧ 0 < K ∧ ∀ a : ℝ, aG ≤ a → ∀ ha : a ≤ 1,
        let α := ENNReal.ofReal a
        let hα : α ≤ 1 := by simpa [α] using ENNReal.ofReal_le_ofReal ha
        let ν := tickLaw I (Fin (2*Γ.Δ)) α hα
        let μ := Measure.infinitePi (fun _ : ℕ => ν)
        (∀ v H (p : List (IntCell d × I)),
          μ {ω | ∀ (k : ℕ) (h : k < p.length),
            markedJumpVertex Γ.table (liftVertex v) (relativeMarks v H) ω (k+1) =
              liftVertex p[k]} = G.pathProbability α v H p) ∧
        (∀ (v : IntCell d × I) (x : IntCell d) (H : Marks (IntCell d) I),
          (∑' k, μ {ω | (markedJumpVertex Γ.table (liftVertex v) (relativeMarks v H) ω k).1 =
            latticePoint x}) ≤ ENNReal.ofReal ((a^H.card)⁻¹*K/(1+‖latticePoint (x-v.1)‖)^2)) ∧
        (∀ v H, ∀ᵐ ω ∂μ, ∀ z,
          {k | markedJumpVertex Γ.table (liftVertex v) (relativeMarks v H) ω k=z}.Finite) ∧
        ∃ Sigma : Matrix (Fin d) (Fin d) ℝ, Sigma.PosDef ∧ ∀ v : IntCell d × I,
          Tendsto (vertexJumpHalfLaw Γ.table (liftVertex v) ν) atTop
            (𝓝 (jumpBrownianHalfLaw Sigma))) ∧
    (letI : NeZero d := ⟨by omega⟩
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
            |(∫ ω, (ORRW.FreshLatticeSymmetry.W d n ω j)^2 ∂law d α hα) - n*σ^2| ≤ D*(n:ℝ)^(0.56:ℝ)) ∧
          (∀ v, Tendsto (vertexJumpHalfLaw Γ.table v ν) atTop (𝓝 (jumpBrownianHalfLaw (σ^2 • 1)))) ∧
          Tendsto (signedJumpHalfLaw (d := d) α hα) atTop (𝓝 (jumpBrownianHalfLaw (σ^2 • 1)))) := by
  constructor
  · intro I F _ _ _ G S
    have rank : 0 < d := by omega
    letI : NeZero (2*(G.periodic rank).Δ) := ⟨G.padded_nonzero rank⟩
    obtain ⟨aG,K,haG,hG,hK,go⟩ := periodic_marked_green_transience_fclt G hd S
    refine ⟨aG,K,haG,hG,hK,?_⟩
    intro a lo hi
    obtain ⟨green,tr,cov,pd,lim⟩ := go a lo hi
    have pos := ENNReal.ofReal_pos.mpr (haG.trans_le lo)
    refine ⟨fun v H p => G.marked_path_law rank _ _ pos v H
      (tr (liftVertex v) (relativeMarks v H)) p,?_,fun v H => tr (liftVertex v) (relativeMarks v H),cov,pd,
      fun v => lim (liftVertex v)⟩
    intro v x H
    simpa only [relativeMarks_card, liftVertex, embed_sub] using
      green (liftVertex v) (relativeMarks v H) (latticePoint x)
  · exact nearest_marked_green_fclt_variance d hd

end ORRW.Theorem11
