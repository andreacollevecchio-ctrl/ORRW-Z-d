import ManuscriptTheorem11
open ORRW.Theorem11.Coupling ORRW.Theorem11.PathMaximum ORRW.Theorem11.ProposalArrays
open ORRW.ManuscriptGeometry ORRW.FreshLatticeSymmetry.NN MeasureTheory
open scoped Classical ENNReal

-- Read the absolute marked Green estimate, including its uniformity, in rank four.
example {I F : Type*} [Fintype I] [Nonempty I] [Fintype F]
    (G : ManuscriptGraph 4 I) (S : SymmetryFamily G F) :
    let Γ := G.periodic (by decide)
    letI : NeZero (2*Γ.Δ) := ⟨G.padded_nonzero (by decide)⟩
    ∃ aG K : ℝ, 0 < aG ∧ aG < 1 ∧ 0 < K ∧ ∀ a : ℝ, aG ≤ a → ∀ ha : a ≤ 1,
      let ν := tickLaw I (Fin (2*Γ.Δ)) (ENNReal.ofReal a)
        (by simpa using ENNReal.ofReal_le_ofReal ha)
      let μ := Measure.infinitePi (fun _ : ℕ => ν)
      ∀ (v : IntCell 4 × I) (x : IntCell 4) (H : Marks (IntCell 4) I),
        (∑' k, μ {ω | (markedJumpVertex Γ.table (liftVertex v) (relativeMarks v H) ω k).1 =
          latticePoint x}) ≤ ENNReal.ofReal ((a^H.card)⁻¹*K/(1+‖latticePoint (x-v.1)‖)^2) := by
  obtain ⟨aG,K,pos,lt,kp,go⟩ := (ORRW.Theorem11.main 4 (by decide)).1 I F G S
  exact ⟨aG,K,pos,lt,kp,fun a lo hi => (go a lo hi).2.1⟩

-- Use the same error constant for every admissible a and every positive n.
example : ∃ aG D : ℝ, 0 < aG ∧ aG < 1 ∧ 0 ≤ D ∧ ∀ a : ℝ, aG ≤ a → ∀ ha : a ≤ 1,
    ∃ q : ℝ, 0.225 ≤ q ∧ q ≤ 0.275 ∧ (a = 1 → q = 1/4) ∧
      ∀ n : ℕ, 1 ≤ n →
        |(∫ ω, (ORRW.FreshLatticeSymmetry.W 4 n ω 0)^2
          ∂law 4 (ENNReal.ofReal a) (by simpa using ENNReal.ofReal_le_ofReal ha)) -
            n*q| ≤ D*(n:ℝ)^(0.56:ℝ) := by
  obtain ⟨aG,_,D,pos,lt,_,dp,go⟩ := (ORRW.Theorem11.main.{0,0} 4 (by decide)).2
  refine ⟨aG,D,pos,lt,dp,?_⟩
  intro a lo hi
  obtain ⟨_,_,σ,_,lower,upper,one,_,err,_⟩ := go a lo hi
  refine ⟨σ^2,?_,?_,?_,fun n hn => err n hn 0⟩
  · norm_num at lower ⊢
    linarith
  · norm_num at upper ⊢
    linarith
  · simpa using one
