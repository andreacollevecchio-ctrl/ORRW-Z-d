import SignedReadyFromPaddedChild
import NearestVarianceFromPeriodicGreen

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11.ProposalArrays ORRW.Theorem11.Coupling ORRW.Theorem11.PathMaximum ORRW.Theorem11.JumpClock
open private ORRW.FreshLatticeSymmetry.NN.labelRow ORRW.FreshLatticeSymmetry.NN.label_run
  ORRW.FreshLatticeSymmetry.NN.label_uniform from PeriodicNearestGreenTransfer
variable {d : ℕ} {L M : Type*} [Fintype L] [Fintype M] [Nonempty L] [Nonempty M]
  [MeasurableSpace L] [MeasurableSpace M] [MeasurableSingletonClass L] [MeasurableSingletonClass M]

/-- Renumbering uniform proposal labels preserves every event on the finite
position path, including events that test its entire past trace. -/
theorem position_event_label_equiv (S : Table (Cell d) Unit M) (T : Table (Cell d) Unit L)
    (f : L ≃ M) (same : ∀ l,S () (f l)=T () l) (a : ℝ≥0∞) (ha : a≤1) (n : ℕ)
    (A : Set (ℕ → Cell d)) :
    (iid (tickLaw Unit M a ha) n).real {w | pos S () (List.ofFn w) ∈ A} =
      (iid (tickLaw Unit L a ha) n).real {w | pos T () (List.ofFn w) ∈ A} := by
  have row : MeasurePreserving (ORRW.FreshLatticeSymmetry.NN.labelRow f) (tickLaw Unit L a ha) (tickLaw Unit M a ha) :=
    measurePreserving_pi _ _ fun _ => (ORRW.FreshLatticeSymmetry.NN.label_uniform f).prod (MeasurePreserving.id (PMF.bernoulli a ha).toMeasure)
  let r := ORRW.FreshLatticeSymmetry.NN.labelRow f
  have word := measurePreserving_pi _ _ fun _ : Fin n => row
  let D := {w : Fin n → Rows Unit M | pos S () (List.ofFn w) ∈ A}
  have pre : (fun (v : Fin n → Rows Unit L) j => r (v j)) ⁻¹' D = {w | pos T () (List.ofFn w) ∈ A} := by
    ext w
    change pos S () (List.ofFn (fun j => r (w j))) ∈ A ↔ _
    have eq : pos S () (List.ofFn (fun j => r (w j))) = pos T () (List.ofFn w) := by
      funext j
      unfold pos
      rw [show List.ofFn (fun j => r (w j))=(List.ofFn w).map r by simp [List.map_ofFn,Function.comp_def],
        ←List.map_take,ORRW.FreshLatticeSymmetry.NN.label_run S T f same]
    rw [eq]; rfl
  exact congrArg ENNReal.toReal ((word.measure_preimage (s := D) D.to_countable.measurableSet.nullMeasurableSet).symm.trans
    (congrArg (iid (tickLaw Unit L a ha) n) pre))

/-- Both inputs refer to the very same normalized periodic graph with its
original labels. The conclusion concerns the genuine-jump nearest-neighbour walk. -/
theorem uniform_tail_of_periodic_green_and_child [NeZero d] (W : Matrix (Fin d) (Fin d) ℝ)
    (inv : IsUnit W.det) (G Cv Kc : ℝ) (g0 : 0 ≤ G) (cv : 0 < Cv) (kk : 0 ≤ Kc+1) (R₀ : ℕ) :
    let Γ := directionGraph (cellEmbedding d) (cellEmbedding_injective d)
    letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
    let S := changeCoordinates W Γ.table
    UniformJumpTail d (fun a ha =>
      (∀ n, GreenBound S a ha G n) ∧ (∀ R ≥ R₀, ChildData S a ha Cv (Pstar d) Kc R)) := by
  intro Γ
  letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
  let S := changeCoordinates W Γ.table
  let e := normalizedEmbedding W inv
  let T := embeddedDirections e
  have inj : Function.Injective e := (matrixCellEquiv W inv).injective.comp (cellEmbedding_injective d)
  obtain ⟨f,same⟩ := periodic_direction_labels (cellEmbedding d) (cellEmbedding_injective d)
  have coords (p : Dir d × Bool) : S () (f p) = halfIdleTable T () p := by
    unfold S changeCoordinates
    rw [show Γ.table () (f p) = _ from same p]
    rcases p with ⟨l,b⟩
    cases b <;> rfl
  have lat : TableInLattice S (matrixCellEquiv W inv) := by
    rintro ⟨⟩ l g j edge
    obtain ⟨⟨u,b⟩,rfl⟩ := f.surjective l
    rw [coords] at edge
    cases b with
    | false => simp [halfIdleTable] at edge
    | true => exact normalized_directions_lattice W inv () u g j edge
  obtain ⟨J,j0,step⟩ := exists_stepBound Γ.table W
  have stepp : ∀ r z, ‖(tick S r z).1-z.1‖ ≤ J := fun r z => by rw [← dist_eq_norm]; exact step r z
  let K := Kc+1
  have padded := long_ready_windows_of_child_estimates (matrixCellEquiv W inv) lat NeZero.one_le J j0 stepp K Cv kk cv
  have big := padded.and ((eventually_freshB_ge R₀).and (eventually_ge_atTop 4))
  have ev := (tendsto_atTop_mono (fun n : ℕ => show n≤2*n by omega) tendsto_id).eventually big
  obtain ⟨n₀,windows⟩ := eventually_atTop.mp (ev.and (signed_ready_windows_of_long_windows (T := T) K kk))
  obtain ⟨a₀,D,half,small,d0,rate⟩ := uniform_tail_of_proposal_readyAt e inj (2*G) (2*K+1) 1
    (by positivity) (by dsimp [K]; linarith) zero_le_one n₀
  refine ⟨a₀,D,half,small,d0,?_⟩
  rintro a ha low ⟨green,child⟩
  have direct (n : ℕ) := normalized_green_of_periodic W inv a ha G n (green (2*n+1))
  refine rate a ha low ⟨embedded_green_sum e inj a ha _ (by positivity) direct, ?_⟩
  intro n hn
  obtain ⟨⟨get,hR,h4⟩,transfer⟩ := windows n hn
  rw [embedded_ready_windows e inj]
  apply transfer a ha
  let A := {Y : ℕ → Cell d | ¬∀ b h, 25*freshh (freshB (2*n))≤h → b+h≤2*n →
    (18:ℝ)/25*h ≤ rc (ReadyAt Y K (2*n)) b h}
  have bound := get (tickLaw _ _ a ha) (spliceChildAt_of_childData S a ha Cv Kc (2*n) h4 (child _ hR)) ()
  exact (position_event_label_equiv S _ f coords a ha (2*n) A).symm.le.trans bound

theorem variance_rate_of_periodic_green_and_child [NeZero d] (W : Matrix (Fin d) (Fin d) ℝ)
    (inv : IsUnit W.det) (G Cv Kc : ℝ) (g0 : 0 ≤ G) (cv : 0 < Cv) (kk : 0 ≤ Kc+1) (R₀ : ℕ) :
    let Γ := directionGraph (cellEmbedding d) (cellEmbedding_injective d)
    letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
    let S := changeCoordinates W Γ.table
    ∃ (a₀ : ℝ≥0∞) (D : ℝ), 2⁻¹ ≤ a₀ ∧ a₀<1 ∧ 0≤D ∧
    ∀ (a : ℝ≥0∞) (ha : a≤1), a₀≤a →
      (∀ n, GreenBound S a ha G n) → (∀ R ≥ R₀, ChildData S a ha Cv (Pstar d) Kc R) →
      ∃ q : ℝ, 0.9/d ≤ q ∧ q ≤ 1.1/d ∧ (a=1 → q=1/(d:ℝ)) ∧
        ∀ (n : ℕ) (k : Fin d), 1≤n → |variance d a ha n k - n*q| ≤ D*(n:ℝ)^(0.56:ℝ) := by
  intro Γ
  letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
  obtain ⟨a₀,D,half,small,hD,rate⟩ := variance_of_uniform_jump_tail (uniform_tail_of_periodic_green_and_child W inv G Cv Kc g0 cv kk R₀)
  exact ⟨a₀,D,half,small,hD,fun a ha low first second => rate a ha low ⟨first,second⟩⟩

#print axioms uniform_tail_of_periodic_green_and_child
#print axioms position_event_label_equiv
#print axioms variance_rate_of_periodic_green_and_child
end ORRW.FreshLatticeSymmetry.NN
