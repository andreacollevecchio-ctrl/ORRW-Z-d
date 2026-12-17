import ClippedJumpClock

/-! Apply the clipped-clock transfer to the proposal rows and the genuine jump count of an
ORRW on a periodic adjacency table. The Euclidean position may include a within-cell offset. -/
open MeasureTheory Filter Topology
open ORRW.Theorem11.ProposalArrays ORRW.Theorem11.JumpClock ORRW.JumpClockTimeChange
namespace ORRW.ClippedJumpClock

attribute [local instance] pathMeas pathBorel

variable {G I L Ω E : Type*} [AddCommGroup G] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (A : Table G I L) (o : I) (R : ℕ → Ω → Rows I L)

noncomputable def tickState (ω : Ω) (n : ℕ) : State G I :=
  run A (0,o,∅) (List.ofFn fun k : Fin n => R k ω)

theorem tickState_succ (ω : Ω) (n : ℕ) :
    tickState A o R ω (n+1) = tick A (R n ω) (tickState A o R ω n) := by
  unfold tickState run
  rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append]
  rfl

theorem count_change (ω : Ω) (k : ℕ) :
    countAt A o R (k+1) ω = countAt A o R k ω +
      (jump (vertex (tickState A o R ω k)) (vertex (tickState A o R ω (k+1))) : ℝ) := by
  rw [countAt_succ, freshCount_snoc, tickState_succ]
  rfl

theorem vertex_hold {ω : Ω} {θ : ℝ} (hp : ClockPath (fun k => countAt A o R k ω) θ) (m k : ℕ)
    (hk : invClock (fun j => countAt A o R j ω) m ≤ k)
    (hlt : k < invClock (fun j => countAt A o R j ω) (m+1)) :
    vertex (tickState A o R ω k) =
      vertex (tickState A o R ω (invClock (fun j => countAt A o R j ω) m)) := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have old := ih (Nat.lt_of_succ_lt hlt)
    by_contra hne
    have hv : vertex (tickState A o R ω k) ≠ vertex (tickState A o R ω (k+1)) := by
      intro he
      exact hne (he.symm.trans old)
    have hm := (hp.invClock_mem m).trans ((monotone_nat_of_le_succ hp.mono) hk)
    have he := count_change A o R ω k
    rw [jump, if_neg hv, Nat.cast_one] at he
    exact (not_le_of_gt hlt) (ClockPath.invClock_le (C := fun j => countAt A o R j ω) _ _
      (by push_cast; linarith))

/-- In cell coordinates the Euclidean position is additive in the cell and translated by
a type-dependent offset. -/
def position (φ : G →+ E) (offset : I → E) (v : G × I) := φ v.1 + offset v.2

variable [Fintype I] [Fintype L]

/-- Sum over the finite adjacency table gives a uniform bound for every single proposal. -/
noncomputable def tableBound (φ : G →+ E) (offset : I → E) : ℝ :=
  ∑ p : I × L, match A p.1 p.2 with
    | none => 0
    | some (g,j) => ‖φ g + offset j - offset p.1‖

omit [NormedSpace ℝ E] in
theorem table_step (φ : G →+ E) (offset : I → E) (s : State G I) (r : Rows I L) :
    ‖position φ offset (vertex (tick A r s)) - position φ offset (vertex s)‖ ≤
      tableBound A φ offset := by
  classical
  let b := fun p : I × L => (A p.1 p.2).elim 0 (fun v => ‖φ v.1 + offset v.2 - offset p.1‖)
  have hb : ∀ p, 0 ≤ b p := by
    intro p
    dsimp [b]
    cases A p.1 p.2 <;> simp
  have bd : b (s.2.1, (r s.2.1).1) ≤ tableBound A φ offset := by
    have h := Finset.single_le_sum (f := b) (fun p _ => hb p)
      (Finset.mem_univ (s.2.1, (r s.2.1).1))
    convert h using 1
    apply Finset.sum_congr rfl
    intro p _
    unfold b
    cases A p.1 p.2 <;> rfl
  obtain ⟨x,i,M⟩ := s
  unfold tick localTick vertex position
  cases h : A i (r i).1 with
  | none =>
    simpa [h, b] using bd
  | some v =>
    obtain ⟨g,j⟩ := v
    simp only [h]
    split_ifs
    · simpa [b, h, map_add, add_comm, add_left_comm, add_assoc, sub_eq_add_neg] using bd
    · simpa using (hb _).trans bd

variable [MeasurableSpace Ω] [MeasurableSpace L] [MeasurableSingletonClass L]
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

noncomputable def tickPos (φ : G →+ E) (offset : I → E) (ω : Ω) (k : ℕ) :=
  position φ offset (vertex (tickState A o R ω k))

omit [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
theorem measurable_tickPos (φ : G →+ E) (offset : I → E) (hR : ∀ k, Measurable (R k)) (k : ℕ) :
    Measurable fun ω => tickPos A o R φ offset ω k :=
  (measurable_of_countable (fun w : Fin k → Rows I L =>
    position φ offset (vertex (run A (0,o,∅) (List.ofFn w))))).comp
    (measurable_pi_iff.2 fun i => hR i)

omit [NormedSpace ℝ E] [MeasurableSpace Ω] [MeasurableSpace L] [MeasurableSingletonClass L]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem genuine_step (φ : G →+ E) (offset : I → E) {ω : Ω} {θ : ℝ}
    (hp : ClockPath (fun k => countAt A o R k ω) θ) (m : ℕ) :
    let τ := invClock (fun k => countAt A o R k ω)
    ‖tickPos A o R φ offset ω (τ (m+1)) - tickPos A o R φ offset ω (τ m)‖ ≤
      tableBound A φ offset := by
  dsimp only
  let τ := invClock (fun k => countAt A o R k ω)
  obtain ⟨k, hk⟩ : ∃ k, τ (m+1) = k+1 := by
    have : m+1 ≤ τ (m+1) := hp.self_le_inv _
    exact ⟨τ (m+1)-1, by omega⟩
  have hstrict : τ m < τ (m+1) := by
    have h1 := hp.lt_succ m
    have h2 := hp.invClock_mem (m+1)
    have h3 : τ m ≤ τ (m+1) := hp.inv_mono (Nat.le_succ m)
    apply lt_of_le_of_ne h3
    intro he
    change countAt A o R (τ m) ω < _ at h1
    change ((m+1 : ℕ) : ℝ) ≤ countAt A o R (τ (m+1)) ω at h2
    rw [he] at h1
    push_cast at h2
    linarith
  have hhold := vertex_hold A o R hp m k (by change τ m ≤ k; omega)
    (by change k < τ (m+1); omega)
  change ‖position φ offset (vertex (tickState A o R ω (τ (m+1)))) - _‖ ≤ _
  rw [hk, tickState_succ]
  unfold tickPos
  rw [← hhold]
  exact table_step A φ offset _ _

/-- Transfer the proposal path limit to the actual vertex process observed at genuine jumps.
The positive-rate clock law of large numbers supplies the only clock assumption. -/
theorem orrw_jump_limit {d : ℕ} (φ : G →+ E) (offset : I → E)
    (P : Measure Ω) [IsProbabilityMeasure P] (hR : ∀ k, Measurable (R k))
    {θ T H : ℝ} (hθ : 0 < θ) (hT : 0 ≤ T) (hTH : T/θ < H)
    (hLLN : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => countAt A o R n ω / n) atTop (𝓝 θ))
    (brownH : Matrix (Fin d) (Fin d) ℝ → ProbabilityMeasure C(Interval H, E))
    (brownT : Matrix (Fin d) (Fin d) ℝ → ProbabilityMeasure C(Interval T, E))
    (V : Matrix (Fin d) (Fin d) ℝ)
    (hlim : Tendsto (fun n => lawOf P (measurable_polygon (measurable_tickPos A o R φ offset hR) H n))
      atTop (𝓝 (brownH V)))
    (hscale : (brownH V).map
      (continuous_timeChange (E := E) T H θ hθ hT hTH.le).measurable.aemeasurable =
        brownT ((θ⁻¹ : ℝ) • V)) :
    Tendsto (fun n => lawOf P (measurable_jumpPolygon (measurable_tickPos A o R φ offset hR)
      (countAt_measurable A o R hR) T n)) atTop (𝓝 (brownT ((θ⁻¹ : ℝ) • V))) := by
  have hp : ∀ᵐ ω ∂P, ClockPath (fun n => countAt A o R n ω) θ :=
    hLLN.mono fun ω h => ⟨countAt_zero A o R ω, fun n => countAt_mono A o R n ω,
      fun n => countAt_step A o R n ω, h, hθ⟩
  apply polygon_jump_limit P (measurable_tickPos A o R φ offset hR) (countAt_measurable A o R hR)
    hθ hT hTH hp _ (tableBound A φ offset) _ brownH brownT V hlim hscale
  · filter_upwards [hp] with ω hω
    intro m k hk hlt
    exact congrArg (position φ offset) (vertex_hold A o R hω m k hk hlt)
  · exact hp.mono fun _ h => genuine_step A o R φ offset h

#print axioms vertex_hold
#print axioms genuine_step
#print axioms orrw_jump_limit

end ORRW.ClippedJumpClock
