import BrownianTubeProbability
import PolicyStoppedComparison
import TangentExport
open Filter Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open ORRW.InnerHitContinuation
namespace OuterEntrance
variable {d : ℕ} {I L F : Type*}
local notation "Row" => Rows I L

/-- A fresh entrance event in coordinates relative to the relaxed site. -/
def tubeEvent (T : Table (Cell d) I L) (i : I) (m : ℕ) (b : ℝ) (v : Cell d) :
    Set (Fin m → Row) :=
  {w | (∀ k ≤ m, ‖pos T i (List.ofFn w) k‖ ≤ 3*b/2) ∧
    dist (pos T i (List.ofFn w) m) v ≤ b/16}

theorem tube_known (T : Table (Cell d) I L) (i : I) (m : ℕ) (b : ℝ) (v : Cell d)
    (w u : Fin m → Row) (e : retryVertexPath T i w = retryVertexPath T i u) :
    w ∈ tubeEvent T i m b v ↔ u ∈ tubeEvent T i m b v := by
  have he (k : ℕ) (hk : k ≤ m) : pos T i (List.ofFn w) k = pos T i (List.ofFn u) k :=
    congrArg (fun x : Cell d × I => x.1) (congrFun e ⟨k,by omega⟩)
  simp only [tubeEvent,mem_setOf_eq,he m le_rfl]
  exact and_congr (forall_congr' fun k => forall_congr' fun hk => by rw [he k hk]) Iff.rfl

noncomputable def directedP (d : ℕ) := tubeP d 2 (1/8) / 2
theorem directedP_pos (d : ℕ) : 0 < directedP d := half_pos (tubeP_pos ..)

theorem tube_tracked (T : Table (Cell d) I L) (i : I) {m n : ℕ} {b : ℝ} (v : Cell d)
    (hv : ‖v‖ = b) (hn : 1 ≤ n) (nb : (n:ℝ) ≤ b) (nm : n^2 ≤ m)
    (err : (m:ℝ)^(0.49:ℝ) ≤ b/32) (w : Fin m → Row)
    (follow : ∀ k ≤ m, dist (pos T i (List.ofFn w) k) (lineTo n (-v) k) ≤
      (m:ℝ)^(0.49:ℝ) + 1/8*n/8) : w ∈ tubeEvent T i m b v := by
  have bn : 0 ≤ b := hv ▸ norm_nonneg _
  constructor
  · intro k hk
    have e : ‖lineTo n (-v) k‖ ≤ b := by
      obtain ⟨h0,h1⟩ := lineTo_coeff n hn k
      unfold lineTo
      rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg h0,norm_neg,hv]
      exact mul_le_of_le_one_left bn h1
    have tr := dist_triangle (pos T i (List.ofFn w) k) (lineTo n (-v) k) 0
    rw [dist_zero_right,dist_zero_right] at tr
    linarith [follow k hk]
  · have endpt : lineTo n (-v) m = v := by
      have hp : (0:ℝ) < n := by exact_mod_cast hn
      have bound : (n:ℝ)^2 ≤ m := by exact_mod_cast nm
      rw [lineTo,min_eq_right bound,div_self (by positivity),one_smul,neg_neg]
    have h := follow m le_rfl
    rw [endpt] at h
    linarith

set_option maxHeartbeats 1400000 in
theorem fresh_directed_tube [Fintype I] [Fintype L] [Nonempty L] [Fintype F]
    [MeasurableSpace L] [MeasurableSingletonClass L] (hd : 1 ≤ d)
    {T : Table (Cell d) I L} (G : Geometry F T) :
    ∃ m₀ : ℕ, ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 2⁻¹ ≤ a →
    ∀ (N m n : ℕ) (b : ℝ) (i : I) (v : Cell d), ‖v‖ = b →
    m₀ ≤ m → m ≤ N → n^2 ≤ m → m ≤ 2*n^2 → tubeR0 d 2 (1/8) ≤ n →
    (n:ℝ) ≤ b → b ≤ 2*n → (m:ℝ)^(0.49:ℝ) ≤ b/32 →
    (m:ℝ)^(-15:ℝ) ≤ directedP d →
    let ν := tickLaw I L a ha
    Splices T ν N →
    (∀ u : Cell d, 0.9 * ‖u‖ ^ 2 ≤ (horizonForm T ν G.root N u : ℝ) ∧
      (horizonForm T ν G.root N u : ℝ) ≤ 1.1 * ‖u‖ ^ 2) →
    directedP d ≤ (words ν m).real (tubeEvent T i m b v) := by
  obtain ⟨m₀,cp⟩ := padded_fresh_coupling G
  refine ⟨m₀,?_⟩
  intro a ha weak N m n b i v hv hm mN nm mn big nb bn err loss ν sp spec
  have hreal := Levy.standardRealizationAt_all I L N
  unfold StandardRealizationAt at hreal
  obtain ⟨Ω,mΩ,_,_,P,hP,U,hU0,hcont,hobs,hind,hlaw⟩ := hreal
  let B := occupationBrownianOf G ν N P hP U hU0 hcont hobs hind hlaw spec
  let w : Fin m → Row := fun _ _ => (Classical.arbitrary L,false)
  let σ := fun _ : Fin m → Row => (0:ℕ)
  have se : stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w} = Set.univ := by
    ext u
    simp [stoppedProposalHistory,σ]
  have mass : words ν m (stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w}) ≠ 0 := by
    rw [se]; simp
  obtain ⟨π,prob,fst,snd,_,bad⟩ := cp m hm a ha weak N mN sp m σ
    (fun _ _ _ => rfl) w (Nat.zero_le _) i mass Ω P U hU0 hcont hobs hind hlaw
  rw [se,ProbabilityTheory.cond_univ] at fst
  let A := excTube B (1/8*n/8) n (2*n^2) (-v)
  let E := tubeEvent T i m b v
  let X := freshBad (fun p : (Fin m → Row) × Ω => fun k =>
    dist (pos T i (List.ofFn p.1) k) (B.path k p.2)) m 0 m
  have bad' : π.real X ≤ (m:ℝ)^(-15:ℝ) := by
    simp only [σ,List.drop_zero] at bad
    exact bad
  have n1 := (tubeR0_ge_one d 2 (show (0:ℝ)<1/8 by norm_num)).trans big
  have sub : Prod.snd ⁻¹' A ⊆ X ∪ Prod.fst ⁻¹' E := by
    intro p hp
    by_cases fail : p ∈ X
    · exact Or.inl fail
    right
    apply tube_tracked T i v hv n1 nb nm err
    intro k hk
    have good : dist (pos T i (List.ofFn p.1) k) (B.path k p.2) ≤ (m:ℝ)^(0.49:ℝ) :=
      le_of_not_gt fun h => fail (mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨⟨hk,by omega⟩,h⟩⟩)
    apply (dist_triangle _ (B.path k p.2) _).trans
    apply add_le_add good
    rw [dist_eq_norm]
    exact hp k (hk.trans mn)
  have lb := tubeMass_uniform hd (by norm_num : (0:ℝ) < 1/8) B big (-v)
    (by rw [norm_neg,hv]; exact bn)
  have upper := (measureReal_mono (μ := π) sub).trans (measureReal_union_le _ _)
  have ea : π.real (Prod.snd ⁻¹' A) = B.law.real A := by
    rw [Measure.real,snd.measure_preimage (excTube_measurable B _ _ _ _).nullMeasurableSet]
    rfl
  have ee : π.real (Prod.fst ⁻¹' E) = (words ν m).real E := by
    rw [Measure.real,fst.measure_preimage (Set.to_countable E).measurableSet.nullMeasurableSet]
    rfl
  rw [ea,ee] at upper
  change tubeP d 2 (1/8) ≤ B.law.real A at lb
  change directedP d ≤ (words ν m).real E
  unfold directedP at loss ⊢
  linarith only [loss,lb,upper,bad']
end OuterEntrance
end ORRW.Theorem11.Coupling
