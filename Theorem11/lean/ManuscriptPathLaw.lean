import ManuscriptTransitionWeights
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

namespace ORRW.ManuscriptGeometry.ManuscriptGraph
open ORRW.Theorem11.Coupling ORRW.Theorem11.JumpClock ORRW.Theorem11.ProposalArrays
open ORRW.Theorem11.PathMaximum ORRW.Theorem11.JumpClock.Interleaving
variable {d : ℕ} {I : Type*} [Fintype I] (G : ManuscriptGraph d I) (hd : 0 < d)
local notation "V" => IntCell d × I
local notation "M" => Marks (IntCell d) I
local notation "L" => Fin (2*PeriodicGraph.Δ (periodic G hd))
local notation "R" => Rows I L
local notation "T" => PeriodicGraph.table (periodic G hd)

theorem follows_split (v : V) (H : M) (w : V) (p : List (V)) :
    follows T (placed v H) (w::p) =
      headTail ⁻¹' (((jumpSet T (placed v H))ᶜ ×ˢ follows T (placed v H) (w::p)) ∪
        (G.crossingRow hd v H w ×ˢ follows T (placed w (insert s(v,w) H)) p)) := by
  ext ω
  simp only [mem_preimage,headTail,mem_union,mem_prod,mem_compl_iff]
  by_cases go : ω 0 ∈ jumpSet T (placed v H)
  · rw [follows_move T _ w p ω go]
    constructor
    · rintro ⟨out,tail⟩
      have h := (G.jump_iff_crossingRow hd v H w _).mp ⟨go,out⟩
      rw [G.crossingRow_update hd h] at tail
      exact Or.inr ⟨h,tail⟩
    · rintro (⟨ng,_⟩|⟨h,tail⟩)
      · exact (ng go).elim
      rw [G.crossingRow_update hd h]
      exact ⟨rfl,tail⟩
  · have no : ω 0 ∉ G.crossingRow hd v H w := fun h => go (G.crossingRow_moves hd h)
    simp only [go,no,not_false_eq_true,true_and,false_and,or_false]
    exact follows_hold T _ _ ω (G.nonjump_holds hd v H (ω 0) go)

variable [NeZero (2*(G.periodic hd).Δ)] (a : ℝ≥0∞) (ha : a ≤ 1)
local notation "ν" => tickLaw I L a ha
local notation "μ" => Measure.infinitePi (fun _ : ℕ => ν)

/-- Splitting off a proposal leaves an independent stream. Cancelling
the contribution of all holds retains exactly the genuine-jump mass. -/
theorem follows_balance (v : V) (H : M) (w : V) (p : List (V)) :
    ν (jumpSet T (placed v H)) * μ (follows T (placed v H) (w::p)) =
      ν (G.crossingRow hd v H w) * μ (follows T (placed w (insert s(v,w) H)) p) := by
  let A := jumpSet T (placed v H)
  let C := G.crossingRow hd v H w
  let E := follows T (placed v H) (w::p)
  let F := follows T (placed w (insert s(v,w) H)) p
  have mA : MeasurableSet A := (Set.to_countable _).measurableSet
  have m1 := mA.compl.prod (measurable_follows T (placed v H) (w::p))
  have m2 := (Set.to_countable C).measurableSet.prod
    (measurable_follows T (placed w (insert s(v,w) H)) p)
  have dj : Disjoint (Aᶜ ×ˢ E) (C ×ˢ F) :=
    Set.disjoint_left.mpr fun _ h g => h.1 (G.crossingRow_moves hd g.1)
  have split : μ E = ν Aᶜ * μ E + ν C * μ F := by
    conv_lhs => rw [show E = _ from G.follows_split hd v H w p]
    rw [(measurePreserving_headTail ν).measure_preimage (m1.union m2).nullMeasurableSet,
        measure_union dj m2,Measure.prod_prod,Measure.prod_prod]
  change ν A * μ E = ν C * μ F
  apply (ENNReal.add_right_inj
    (ENNReal.mul_ne_top (measure_ne_top ν Aᶜ) (measure_ne_top μ E))).mp
  rw [← split,← add_mul,add_comm,measure_add_measure_compl mA,measure_univ,one_mul]

/-- The complete distribution of each finite witnessed path, for any
strictly positive attraction parameter up to and including one. -/
theorem follows_probability (ap : 0 < a) (v : V) (H : M) (p : List (V)) :
    μ (follows T (placed v H) p) = G.pathProbability a v H p := by
  induction p generalizing v H with
  | nil =>
    have eq : follows T (placed v H) [] = univ := by ext ω; simp [follows]
    rw [eq,measure_univ,pathProbability]
  | cons w p ih =>
    let c : ℝ≥0∞ := (Fintype.card L : ℝ≥0∞)⁻¹ * a
    have cp : c ≠ 0 := (ENNReal.mul_pos (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)).ne' ap.ne').ne'
    have cf : c ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (ne_top_of_le_ne_top ENNReal.one_ne_top ha)
    let J := ν (jumpSet T (placed v H))
    let E := μ (follows T (placed v H) (w::p))
    let Z := ∑ z ∈ G.neighbors v, G.edgeWeight a v H z
    have bal : J * E = c * G.edgeWeight a v H w * G.pathProbability a w (insert s(v,w) H) p := by
      rw [← ih,← show ν (G.crossingRow hd v H w) = c * G.edgeWeight a v H w from
        G.crossingRow_mass hd a ha ap v H w]
      exact G.follows_balance hd a ha v H w p
    calc
      E = J⁻¹ * (J * E) := by
        rw [← mul_assoc,ENNReal.inv_mul_cancel (G.jumpSet_pos hd a ha ap v H).ne'
          (measure_ne_top _ _),one_mul]
      _ = (c⁻¹ * c) * ((G.edgeWeight a v H w * Z⁻¹) *
          G.pathProbability a w (insert s(v,w) H) p) := by
        rw [bal,show J = c * Z from G.jumpSet_mass hd a ha ap v H,
          ENNReal.mul_inv (Or.inl cp) (Or.inl cf)]
        ac_rfl
      _ = _ := by rw [ENNReal.inv_mul_cancel cp cf,one_mul,pathProbability,div_eq_mul_inv]

/-- The very inverse clock in the Green sum has the manuscript's path
probabilities. Transience is used only to exclude unattained levels.
The witnessed probability formula above does not require it. -/
theorem marked_path_law (ap : 0 < a) (v : V) (H : M)
    (tr : ∀ᵐ ω ∂μ, ∀ z,
      {k | markedJumpVertex T (liftVertex v) (relativeMarks v H) ω k = z}.Finite)
    (p : List (V)) :
    μ {ω | ∀ (k : ℕ) (h : k < p.length),
      markedJumpVertex T (liftVertex v) (relativeMarks v H) ω (k+1) = liftVertex p[k]} =
        G.pathProbability a v H p := by
  rw [← G.follows_probability hd a ha ap]
  apply measure_congr
  filter_upwards [tr] with ω h
  exact propext (follows_iff_jumps T _ _ ω h p).symm

end ORRW.ManuscriptGeometry.ManuscriptGraph
