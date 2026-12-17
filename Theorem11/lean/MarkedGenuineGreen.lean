import FiniteMarkPathLaw
import PeriodicGreenSpliceBase

/-! # The inverse-square Green bound for arbitrary finite initial marks -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum JumpClock
variable {d : ℕ} {I L : Type*}
local notation "Row" => Rows I L
local notation "S" => Cell d × I × Marks (Cell d) I
local notation "V" => Cell d × I

private def firstRows (ω : ℕ → Row) (t : ℕ) := List.ofFn (fun j : Fin t => ω j)

noncomputable def markedStreamVertex (T : Table (Cell d) I L) (s : S) (ω : ℕ → Row) (t : ℕ) :=
  vertex (run T s (firstRows ω t))

private noncomputable def markedCount (T : Table (Cell d) I L) (s : S) (ω : ℕ → Row) (t : ℕ) :=
  jumpCount T s (firstRows ω t)

/-- The walk sampled at its genuine-jump times, with the initial marks retained
both in the counter and in the walk that is evaluated. -/
noncomputable def markedJumpVertex (T : Table (Cell d) I L) (v : V) (H : Marks (Cell d) I)
    (ω : ℕ → Row) (m : ℕ) := markedStreamVertex T (v.1,v.2,H) ω
      (invClock (fun t => (markedCount T (v.1,v.2,H) ω t : ℝ)) m)

@[simp] theorem markedJumpVertex_empty (T : Table (Cell d) I L) (v : V) (ω : ℕ → Row) (m : ℕ) :
    markedJumpVertex T v ∅ ω m = freshJumpVertex T v ω m := rfl

section Green
variable [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]
variable (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a ≤ 1)
local notation "ν" => tickLaw I L a ha
local notation "streamLaw" => Measure.infinitePi (fun _ : ℕ => ν)

private theorem endpoint_on_stream (s : S) (x : Cell d) (t : ℕ) :
    streamLaw {ω | (markedStreamVertex T s ω t).1=x} =
      words ν t {w | (run T s (List.ofFn w)).1=x} := by
  unfold words
  rw [← coordinate_law ν t, Measure.map_apply (measurable_pi_lambda _ (fun j => measurable_pi_apply _))
    (Set.to_countable _).measurableSet]
  rfl

/-- The initial-mark factor holds on the infinite proposal stream, with the
same Green constant and the initial vertex allowed anywhere. -/
theorem marked_stream_green (pos : 0 < a.toReal) (K : ℝ) (green : ∀ n, GreenBound T a ha K n)
    (v : V) (H : Marks (Cell d) I) (x : Cell d) :
    (∑' t, streamLaw {ω | (markedStreamVertex T (v.1,v.2,H) ω t).1=x}) ≤
      ENNReal.ofReal ((a.toReal^H.card)⁻¹*K/(1+‖x-v.1‖)^2) := by
  let c := (a.toReal^H.card)⁻¹
  have cp : 0 ≤ c := by dsimp [c]; positivity
  have each (t : ℕ) : streamLaw {ω | (markedStreamVertex T (v.1,v.2,H) ω t).1=x} ≤
      ENNReal.ofReal c * streamLaw {ω | (streamVertex T v.2 ω t).1=x-v.1} := by
    have moved : {ω | (streamVertex T v.2 ω t).1=x-v.1} =
        {ω | (markedStreamVertex T (v.1,v.2,∅) ω t).1=x} := by
      ext ω
      rw [Set.mem_setOf_eq,Set.mem_setOf_eq]
      have start : (v.1,v.2,(∅ : Marks (Cell d) I)) = translate v.1 (0,v.2,∅) := by simp [translate]
      rw [markedStreamVertex,start,translatedRun]
      change (streamVertex T v.2 ω t).1=x-v.1 ↔ v.1+(streamVertex T v.2 ω t).1=x
      rw [eq_sub_iff_add_eq,add_comm]
    rw [moved,endpoint_on_stream,endpoint_on_stream]
    have comp := finite_mark_endpoint_domination T a ha t v H x
    have val := mul_le_mul_of_nonneg_left comp cp
    have factor : c * a.toReal^H.card = 1 := inv_mul_cancel₀ (pow_pos pos _).ne'
    rw [← mul_assoc,factor,one_mul] at val
    simpa only [ENNReal.ofReal_mul cp,ofReal_measureReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal val
  calc
    _ ≤ ∑' t, ENNReal.ofReal c * streamLaw {ω | (streamVertex T v.2 ω t).1=x-v.1} := ENNReal.tsum_le_tsum each
    _ = _ := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal c * ENNReal.ofReal (K/(1+‖x-v.1‖)^2) :=
      mul_le_mul_left' (streamGreen_of_finite_bounds T a ha K green v.2 (x-v.1)) _
    _ = _ := by rw [← ENNReal.ofReal_mul cp, ← mul_div_assoc]

private theorem marked_finite_cells (pos : 0 < a.toReal) (K : ℝ) (green : ∀ n, GreenBound T a ha K n)
    (v : V) (H : Marks (Cell d) I) :
    ∀ᵐ ω ∂streamLaw, ∀ x : Cell d, {t | (markedStreamVertex T (v.1,v.2,H) ω t).1=x}.Finite := by
  have atCell (x : Cell d) : ∀ᵐ ω ∂streamLaw, {t | (markedStreamVertex T (v.1,v.2,H) ω t).1=x}.Finite :=
    ae_finite_setOf_mem (μ := streamLaw) (s := fun t => {ω | (markedStreamVertex T (v.1,v.2,H) ω t).1=x})
      ((marked_stream_green T a ha pos K green v H x).trans_lt ENNReal.ofReal_lt_top).ne
  have wordsOK : ∀ᵐ ω ∂streamLaw, ∀ p : List Row,
      {t | (markedStreamVertex T (v.1,v.2,H) ω t).1=(run T (v.1,v.2,H) p).1}.Finite :=
    ae_all_iff.mpr (fun p => atCell _)
  filter_upwards [wordsOK] with ω all
  intro x
  by_cases hit : ∃ t, (markedStreamVertex T (v.1,v.2,H) ω t).1=x
  · obtain ⟨t,rfl⟩ := hit
    exact all (firstRows ω t)
  · exact Set.finite_empty.subset fun t h => False.elim (hit ⟨t,h⟩)

end Green

private theorem markedCount_succ (T : Table (Cell d) I L) (s : S) (ω : ℕ → Row) (t : ℕ) :
    markedCount T s ω (t+1) = markedCount T s ω t +
      jump (markedStreamVertex T s ω t) (markedStreamVertex T s ω (t+1)) := by
  have next : firstRows ω (t+1) = firstRows ω t ++ [ω t] := by
    unfold firstRows
    rw [List.ofFn_succ',List.concat_eq_append]
    rfl
  simp [markedCount,markedStreamVertex,next,jumpCount_append,jumpCount,run,List.foldl_append]

private theorem markedCount_attains (T : Table (Cell d) I L) (s : S) (ω : ℕ → Row)
    (fin : ∀ x : Cell d, {t | (markedStreamVertex T s ω t).1=x}.Finite) (m : ℕ) :
    ∃ t, m ≤ markedCount T s ω t := by
  let C := markedCount T s ω
  let Y := markedStreamVertex T s ω
  have step (t : ℕ) : C (t+1) = C t + jump (Y t) (Y (t+1)) := markedCount_succ T s ω t
  have mono : Monotone C := monotone_nat_of_le_succ fun t => (step t).symm ▸ Nat.le_add_right _ _
  induction m with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨n,hn⟩ := ih
    have existsChange : ∃ t ≥ n, Y t ≠ Y (t+1) := by
      by_contra missing
      have stable (t : ℕ) (ht : n ≤ t) : Y t = Y (t+1) :=
        Classical.byContradiction fun ne => missing ⟨t,ht,ne⟩
      have constant (k : ℕ) : Y (n+k) = Y n := by
        induction k with
        | zero => rfl
        | succ k ih => exact (stable (n+k) (by omega)).symm.trans ih
      have all : (Set.Ici n).Finite := (fin (Y n).1).subset (by
        intro t ht
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
        exact congrArg Prod.fst (constant k))
      obtain ⟨B,hB⟩ := all.bddAbove
      have le := hB (show n+B+1 ∈ Set.Ici n by change n ≤ n+B+1; omega)
      omega
    obtain ⟨t,ht,move⟩ := existsChange
    refine ⟨t+1,?_⟩
    change m+1 ≤ C (t+1)
    rw [step,jump,if_neg move]
    exact Nat.succ_le_succ (hn.trans (mono ht))

private theorem markedCount_inverse (T : Table (Cell d) I L) (s : S) (ω : ℕ → Row)
    (fin : ∀ x : Cell d, {t | (markedStreamVertex T s ω t).1=x}.Finite) (m : ℕ) :
    let C := markedCount T s ω
    C (invClock (fun t => (C t : ℝ)) m) = m := by
  intro C
  let τ := invClock (fun t => (C t : ℝ)) m
  have non : {t : ℕ | (m:ℝ) ≤ C t}.Nonempty := by
    obtain ⟨t,h⟩ := markedCount_attains T s ω fin m
    exact ⟨t,by exact_mod_cast h⟩
  have lowReal : (m:ℝ) ≤ (C τ : ℝ) := Nat.sInf_mem non
  have lower : m ≤ C τ := by exact_mod_cast lowReal
  apply le_antisymm _ lower
  change C τ ≤ m
  cases e : τ with
  | zero => simp [C,markedCount,firstRows,jumpCount]
  | succ t =>
    have before : C t < m := by
      apply lt_of_not_ge
      intro reached
      have h : τ ≤ t := Nat.sInf_le (s := {t : ℕ | (m:ℝ) ≤ C t}) (by exact_mod_cast reached)
      omega
    have step := markedCount_succ T s ω t
    change C (t+1) = C t + _ at step
    rw [step]
    unfold jump
    split <;> omega


section Jumps
variable [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]
variable (T : Table (Cell d) I L) (a : ℝ≥0∞) (ha : a ≤ 1)
local notation "law" => Measure.infinitePi (fun _ : ℕ => tickLaw I L a ha)

/-- Each genuine jump charges a distinct proposal tick, with the same initial
marking in both walks. This retains the marked proposal Green constant. -/
theorem marked_jump_green_of_fresh_bounds (pos : 0 < a.toReal) (K : ℝ)
    (green : ∀ n, GreenBound T a ha K n) (v : V) (H : Marks (Cell d) I) (x : Cell d) :
    (∑' m, law {ω | (markedJumpVertex T v H ω m).1=x}) ≤
      ENNReal.ofReal ((a.toReal^H.card)⁻¹*K/(1+‖x-v.1‖)^2) := by
  let s : S := (v.1,v.2,H)
  let E (t : ℕ) := {ω : ℕ → Row | (markedStreamVertex T s ω t).1=x}
  let F (m t : ℕ) := E t ∩ {ω : ℕ → Row | markedCount T s ω t=m}
  have mh (m t : ℕ) : MeasurableSet (F m t) := by
    let rows := fun (ω : ℕ → Row) (j : Fin t) => ω j
    have mr : Measurable rows := measurable_pi_lambda _ fun _ => measurable_pi_apply _
    let B := {w : Fin t → Row | (run T s (List.ofFn w)).1=x ∧ jumpCount T s (List.ofFn w)=m}
    exact mr ((Set.to_countable B).measurableSet)
  have charge (m : ℕ) : law {ω | (markedJumpVertex T v H ω m).1=x} ≤ ∑' t, law (F m t) := by
    apply le_trans (measure_mono_ae (t := ⋃ t, F m t) ?_) (measure_iUnion_le _)
    filter_upwards [marked_finite_cells T a ha pos K green v H] with ω fin hit
    exact mem_iUnion.mpr ⟨_,hit,markedCount_inverse T s ω fin m⟩
  have once (t : ℕ) : (∑' m, law (F m t)) ≤ law (E t) := by
    have disj : Pairwise (fun m l => Disjoint (F m t) (F l t)) := by
      intro m l ne
      exact Set.disjoint_left.mpr (fun _ hm hl => ne (hm.2.symm.trans hl.2))
    rw [← measure_iUnion disj (fun m => mh m t)]
    exact measure_mono (iUnion_subset (fun _ => inter_subset_left))
  calc
    _ ≤ ∑' m, ∑' t, law (F m t) := ENNReal.tsum_le_tsum charge
    _ = ∑' t, ∑' m, law (F m t) := ENNReal.tsum_comm
    _ ≤ ∑' t, law (E t) := ENNReal.tsum_le_tsum once
    _ ≤ _ := marked_stream_green T a ha pos K green v H x

theorem marked_jump_transience_of_fresh_bounds (pos : 0 < a.toReal) (K : ℝ)
    (green : ∀ n, GreenBound T a ha K n) (v : V) (H : Marks (Cell d) I) :
    ∀ᵐ ω ∂law, ∀ z : V, {m | markedJumpVertex T v H ω m=z}.Finite := by
  have atWord (p : List Row) : ∀ᵐ ω ∂law,
      {m | (markedJumpVertex T v H ω m).1=(run T (v.1,v.2,H) p).1}.Finite :=
    ae_finite_setOf_mem (μ := law) (s := fun m => {ω | (markedJumpVertex T v H ω m).1 = _})
      ((marked_jump_green_of_fresh_bounds T a ha pos K green v H _).trans_lt ENNReal.ofReal_lt_top).ne
  filter_upwards [ae_all_iff.mpr atWord] with ω all
  intro z
  by_cases hz : ∃ m, markedJumpVertex T v H ω m=z
  · obtain ⟨m,rfl⟩ := hz
    exact (all _).subset (fun _ hit => congrArg Prod.fst hit)
  · exact Set.finite_empty.subset fun _ h => False.elim (hz ⟨_,h⟩)

end Jumps

/-- The Green and transience clauses for every finite marking, with a single
constant. The large splice and entrance estimates refer to the fresh normalized
table, while the conclusions use the original graph and its genuine-jump clock. -/
theorem periodic_marked_green_of_large_splices {F : Type*} [Fintype I] [DecidableEq I] [Fintype F]
    (Γ : PeriodicGraph (Cell d) I) [NeZero (2*Γ.Δ)] (G : Geometry F Γ.table)
    (hd : 4 ≤ d) (connected : LatticeConnected Γ.table)
    (undirected : ∀ i g j, (g,j) ∈ Γ.nbr i → (-g,i) ∈ Γ.nbr j) (N : ℕ) :
    ∃ (W : Matrix (Fin d) (Fin d) ℝ) (_ : IsUnit W.det) (a₀ : ℝ≥0∞) (b₀ : ℕ),
      2⁻¹ ≤ a₀ ∧ a₀ < 1 ∧ ∀ b ≥ b₀, ∀ A : ℝ, 153600 ≤ A → ∃ K : ℝ, 0 < K ∧
      ∀ (a : ℝ≥0∞) (ha : a ≤ 1), a₀ ≤ a →
        let S' := changeCoordinates W Γ.table
        let ν := tickLaw I (Fin (2*Γ.Δ)) a ha
        let μ := Measure.infinitePi (fun _ : ℕ => ν)
        (∀ m > N, SpliceStage S' ν m) →
        (∀ n j, 100*(greenScale b j)^2 < n →
          EntranceFailureFam S' a ha A 1 (fun i x => recordedFailure S' i x (greenCap A)) n (greenScale b j)) →
        (∀ n, GreenBound Γ.table a ha K n) ∧
        (∀ (v : V) (H : Marks (Cell d) I) x, (∑' m, μ {ω | (markedJumpVertex Γ.table v H ω m).1=x}) ≤
          ENNReal.ofReal ((a.toReal^H.card)⁻¹*K/(1+‖x-v.1‖)^2)) ∧
        ∀ v H, ∀ᵐ ω ∂μ, ∀ z, {m | markedJumpVertex Γ.table v H ω m=z}.Finite := by
  obtain ⟨W,inv,a₀,b₀,half,one,bound⟩ := periodic_green_of_large_splices Γ G hd connected undirected N
  refine ⟨W,inv,a₀,b₀,half,one,?_⟩
  intro b hb A hA
  obtain ⟨K,hK,est⟩ := bound b hb A hA
  refine ⟨K,hK,?_⟩
  intro a ha weak S' ν μ stages entrances
  have green := (est a ha weak stages entrances).1
  have pos : 0 < a.toReal := ENNReal.toReal_pos
    (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ≥0∞) < 2⁻¹) (half.trans weak)))
    (ne_top_of_le_ne_top ENNReal.one_ne_top ha)
  exact ⟨green,marked_jump_green_of_fresh_bounds Γ.table a ha pos K green,
    marked_jump_transience_of_fresh_bounds Γ.table a ha pos K green⟩

/-- At a=1 the marked Green and transience clauses have only graph hypotheses. -/
theorem periodic_unreinforced_marked_green {F : Type*} [Fintype I] [DecidableEq I] [Fintype F]
    (Γ : PeriodicGraph (Cell d) I) [NeZero (2*Γ.Δ)] (G : Geometry F Γ.table)
    (hd : 4 ≤ d) (connected : LatticeConnected Γ.table)
    (undirected : ∀ i g j, (g,j) ∈ Γ.nbr i → (-g,i) ∈ Γ.nbr j) :
    ∃ K : ℝ, 0 < K ∧
      let μ := Measure.infinitePi (fun _ : ℕ => tickLaw I (Fin (2*Γ.Δ)) 1 le_rfl)
      (∀ (v : V) (H : Marks (Cell d) I) x, (∑' m, μ {ω | (markedJumpVertex Γ.table v H ω m).1=x}) ≤
        ENNReal.ofReal (K/(1+‖x-v.1‖)^2)) ∧
      ∀ v H, ∀ᵐ ω ∂μ, ∀ z, {m | markedJumpVertex Γ.table v H ω m=z}.Finite := by
  obtain ⟨K,hK,green,_,_⟩ := periodic_unreinforced_green Γ G hd connected undirected
  refine ⟨K,hK,?_,marked_jump_transience_of_fresh_bounds Γ.table 1 le_rfl (by simp) K green⟩
  intro v H x
  simpa using marked_jump_green_of_fresh_bounds Γ.table 1 le_rfl (by simp) K green v H x

#print axioms markedJumpVertex_empty
#print axioms marked_stream_green
#print axioms marked_jump_green_of_fresh_bounds
#print axioms marked_jump_transience_of_fresh_bounds
#print axioms periodic_marked_green_of_large_splices
#print axioms periodic_unreinforced_marked_green
end ORRW.Theorem11.Coupling
