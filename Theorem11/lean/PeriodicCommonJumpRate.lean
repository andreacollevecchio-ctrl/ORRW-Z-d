import PeriodicClockInputs
import ClockStartingType
import ControllerStepCutoff

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal Topology
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum JumpClock TypeSynchronization
variable {d : ℕ} {I F : Type*} [Fintype I]

/-- A single deterministic positive rate for every fresh starting type, on
one probability-one event. The inverse-clock statement is locally uniform
on each compact time interval. -/
def CommonJumpRate {G L : Type*} [AddCommGroup G] [MeasurableSpace L]
    (T : Table G I L) (ν : Measure (Rows I L)) [IsProbabilityMeasure ν] (θ : ℝ) : Prop :=
  0 < θ ∧ ∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ => ν)), ∀ o : I,
    let C := fun n => countAt T o (fun k v => v k) n ω
    Tendsto (fun n : ℕ => C n / n) atTop (𝓝 θ) ∧
    ∀ H ε : ℝ, 0≤H → 0<ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc (0:ℝ) H,
      |(invClock C ⌊(n:ℝ)*t⌋₊ : ℝ)/n - t/θ| ≤ ε

theorem periodic_common_rate_of_child (Γ : PeriodicGraph (Cell d) I) [NeZero (2*Γ.Δ)] (G : Geometry F Γ.table)
    (lat : LatticeTable Γ.table) (hd : 1≤d)
    (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det)
    (C Cv Kc : ℝ) (C0 : 0≤C) (cv : 0<Cv) (kc : 0≤Kc+1) (R₀ : ℕ) :
    let S := changeCoordinates W Γ.table
    ∃ a₀ : ℝ≥0∞, 2⁻¹≤a₀ ∧ a₀<1 ∧ ∀ a (ha : a≤1), a₀≤a →
      (∀ n, GreenBound S a ha C n) → (∀ R ≥ R₀, ChildData S a ha Cv (Pstar d) Kc R) →
      ∃ θ : ℝ, a.toReal/(2*Γ.Δ:ℕ) ≤ θ ∧ θ ≤ 1/2 ∧
        CommonJumpRate Γ.table (tickLaw I (Fin (2*Γ.Δ)) a ha) θ := by
  intro S
  obtain ⟨c,half,lt,go⟩ := periodic_clock_splice_of_child Γ G lat hd W inv C Cv Kc C0 cv kc R₀
  refine ⟨c,half,lt,?_⟩
  intro a ha low green child
  obtain ⟨retry,D,D0,sp⟩ := go a ha low green child
  let ν := tickLaw I (Fin (2*Γ.Δ)) a ha
  let P := Measure.infinitePi (fun _ : ℕ => ν)
  let X := fun (k : ℕ) (v : ℕ → Rows I (Fin (2*Γ.Δ))) => v k
  have weak := half.trans low
  haveI : Nonempty I := ⟨G.root⟩
  obtain ⟨θ,lo,hi,pos,root,_⟩ := jump_clock_graph_limit Γ a ha
    (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ≥0∞)<2⁻¹) weak)) G.root D D0 sp
  let Gs := geometryInNewCoordinates G W inv
  let h := Gs.height+1
  let B := forcingRows Gs.label
  have height (i) : Gs.parent^[h] i=Gs.root := by rw [show h=Gs.height+1 from rfl,Function.iterate_succ_apply,Gs.reaches]
  have force (s : State (Cell d) I) (b : List (Rows I (Fin (2*Γ.Δ)))) (len : b.length=h)
      (good : ∀ r ∈ b, r ∈ B) : (run S s b).2.1=Gs.root := by
    rw [forcedBlockType S Gs.root Gs.parent Gs.fixes _ _ (fun r hr =>
      forcingRowsWork S Gs.root Gs.parent Gs.label Gs.hold Gs.parentEdge _ (good r hr)),len,height]
  let E := Set.pi univ (fun _ : Fin h => B)
  have lb := forcingUniformLower Gs.label a ha weak h
  have ep : 0<(words ν h).real E := ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le lb.1 lb.2)) (measure_ne_top _ _)
  let q := 1-(words ν h).real E
  have q0 : 0≤q := sub_nonneg.mpr (measureReal_le_one)
  have miss : (words ν h).real {w | ¬∀ r ∈ List.ofFn w,r ∈ B} ≤ q := by
    rw [show {w : Word I (Fin (2*Γ.Δ)) h | ¬∀ r ∈ List.ofFn w, r ∈ B}=Eᶜ by
      ext w
      change (¬∀ r ∈ List.ofFn w, r ∈ B) ↔ ¬w ∈ E
      apply not_congr
      constructor
      · intro good j _
        exact good (w j) (List.mem_ofFn.mpr ⟨j,rfl⟩)
      · intro good r hr
        obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
        exact good j (Set.mem_univ j)]
    rw [measureReal_compl E.to_countable.measurableSet,measureReal_univ_eq_one]
  have tail := start_count_difference_tail S ν Gs.root B h (Nat.zero_lt_succ _) force q q0
    (by dsimp [q]; linarith) miss retry
  have sub := count_difference_sublinear S ν (2+h) G.root (tail.mono fun _ hx o => hx o G.root)
  refine ⟨θ,lo,hi,pos,?_⟩
  filter_upwards [root,sub] with ω rooted diff
  intro o
  let f := fun n => countAt Γ.table o X n ω
  have delta := diff o
  simp only [countAt,S,freshCount_in_new_coordinates Γ.table W inv] at delta
  have conv : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 θ) := by
    have plus := delta.add rooted
    simpa only [countAt,X,f,sub_div,sub_add_cancel,zero_add] using plus
  have clock : ClockPath f θ := ⟨countAt_zero Γ.table o X ω,fun n => countAt_mono Γ.table o X n ω,
    fun n => countAt_step Γ.table o X n ω,conv,pos⟩
  exact ⟨conv,clock.uniform⟩

#print axioms periodic_common_rate_of_child
end ORRW.Theorem11.Coupling
