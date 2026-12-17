import GenuineJumpForcing

open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal Classical
namespace ORRW.Theorem11.GridCoupling.GenuineJump
variable {L : Type*} [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]

omit [Nonempty L] in
theorem direction_meas (old : L → Bool) (l : L) : MeasurableSet (directionEvent old l) := by
  apply MeasurableSet.iUnion
  intro n
  exact MeasurableSet.pi (Set.to_countable _) (fun _ _ => (Set.to_countable _).measurableSet)

omit [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L] in
private theorem direction_unique (old : L → Bool) {l u : L} {v : Row L}
    (hl : v ∈ directionEvent old l) (hu : v ∈ directionEvent old u) : l=u := by
  obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hl
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hu
  have hit {k : ℕ} {z : L} (h : v ∈ hits (acceptable old)ᶜ (acceptedAt old z) k) :
      (v k).1 = z ∧ v k ∈ acceptable old := by
    have got := h k (Finset.mem_range.mpr (by omega))
    simp only [if_pos rfl] at got
    obtain ⟨label,coin⟩ := got
    change (v k).1=z at label
    refine ⟨label,?_⟩
    cases e : old z <;> simp_all [acceptable]
  have no {k t : ℕ} {z : L} (h : v ∈ hits (acceptable old)ᶜ (acceptedAt old z) k) (ht : t<k) :
      v t ∉ acceptable old := by simpa [ht.ne] using h t (Finset.mem_range.mpr (by omega))
  rcases lt_trichotomy m n with lt|eq|gt
  · exact False.elim (no hn lt (hit hm).2)
  · subst n; exact (hit hm).1.symm.trans (hit hn).1
  · exact False.elim (no hm gt (hit hn).2)

def pathAtom {n : ℕ} (marks : List L → L → Bool) (path : Fin n → L) : Set (Fin n → Row L) :=
  Set.pi Set.univ (fun j => directionEvent (marks ((List.ofFn path).take j.val)) (path j))

def forcedAtom {n : ℕ} (marks : List L → L → Bool) (visits : (Fin n → L) → Finset (Fin n))
    (path : Fin n → L) : Set (Fin n → Row L) :=
  pathAtom marks path ∩ Set.pi (visits path : Set (Fin n)) (fun j => forcedDirection (path j))

omit [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L] in
theorem path_disjoint {n : ℕ} (marks : List L → L → Bool) :
    Pairwise (fun p q : Fin n → L => Disjoint (pathAtom marks p) (pathAtom marks q)) := by
  intro p q ne
  apply Set.disjoint_left.mpr
  intro v hp hq
  apply ne
  have eq (t : ℕ) : ∀ ht : t<n, p ⟨t,ht⟩ = q ⟨t,ht⟩ := by
    induction t using Nat.strong_induction_on with
    | h t prev =>
      intro ht
      let j : Fin n := ⟨t,ht⟩
      have samePrior : (List.ofFn p).take t = (List.ofFn q).take t := by
        apply List.ext_getElem
        · simp
        · intro k hk _
          have less : k<t := by simpa [Nat.min_eq_left ht.le] using hk
          simpa using prev k less (less.trans ht)
      have right := hq j (Set.mem_univ _)
      change v j ∈ directionEvent (marks ((List.ofFn q).take t)) (q j) at right
      rw [← samePrior] at right
      exact direction_unique _ (hp j (Set.mem_univ _)) right
  exact funext (fun j => eq j j.isLt)

private theorem tangent_sum {α : Type*} (E : Finset α) (weight X : α → ℝ) (c U p : ℝ)
    (hw : ∀ i, 0≤weight i) (hc : 0≤c) (hU : 0≤U) (hp : 0<p)
    (mass : p ≤ ∑ i ∈ E, weight i) (mean : ∑ i ∈ E, weight i*X i ≤ U) :
    p*Real.exp (-(c*U/p)) ≤ ∑ i ∈ E, weight i * Real.exp (-(c*X i)) := by
  let q := ∑ i ∈ E, weight i
  let θ := c*U/q
  let K := Real.exp (-θ)
  have qp : 0<q := hp.trans_le mass
  have qt : q*θ=c*U := by dsimp [θ]; field_simp
  have tangent (i) : K*(1-c*X i+θ) ≤ Real.exp (-(c*X i)) := by
    have t := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-c*X i+θ)) (Real.exp_nonneg (-θ))
    dsimp [K]; rw [← Real.exp_add] at t
    convert t using 2 <;> ring
  have lower : ∑ i ∈ E, weight i*(K*(1-c*X i+θ)) =
      K*(q - c*(∑ i ∈ E, weight i*X i)+ q*θ) := by
    dsimp only [q]
    simp only [Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib,←Finset.sum_add_distrib,mul_add,mul_sub]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have t := Finset.sum_le_sum (s := E) (fun i _ => mul_le_mul_of_nonneg_left (tangent i) (hw i))
  rw [lower,qt] at t
  have qk : q*K ≤ _ := (show q*K ≤ K*(q-c*(∑ i ∈ E, weight i*X i)+c*U) by
    rw [mul_comm q]; apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left mean hc]).trans t
  apply le_trans _ qk
  exact mul_le_mul mass (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left (mul_nonneg hc hU) hp mass)))
    (Real.exp_nonneg _) qp.le

/-- The manuscript's one-attempt forcing estimate on the direct jump clock.
The exceptional directions can be selected using the whole reference path.
The visit budget only needs to hold on the chosen reference event. -/
theorem jump_path_retry {n : ℕ} (a : ℝ≥0∞) (ha : a ≤ 1) (half : 1/2 ≤ a.toReal)
    (marks : List L → L → Bool) (visits : (Fin n → L) → Finset (Fin n))
    (E : Finset (Fin n → L)) (p U : ℝ) (hp : 0<p) (hU : 0≤U) :
    let μ := Measure.pi (fun _ : Fin n => rowLaw' L a ha)
    p ≤ μ.real (⋃ z ∈ E,pathAtom marks z) →
    (∑ z ∈ E, μ.real (pathAtom marks z)*((visits z).card:ℝ)) ≤ U →
    p*Real.exp (-(4*(1-a.toReal)*U/p)) ≤ μ.real (⋃ z ∈ E,forcedAtom marks visits z) := by
  intro μ mass mean
  have a1 : a.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top ha
  have ap : 0<a := by by_contra! h; have := nonpos_iff_eq_zero.mp h; simp [this] at half; linarith
  have ms (z : Fin n → L) : MeasurableSet (pathAtom marks z) :=
    MeasurableSet.pi (Set.to_countable _) (fun _ _ => direction_meas _ _)
  have safe (z : Fin n → L) : MeasurableSet (forcedAtom marks visits z) :=
    (ms z).inter (MeasurableSet.pi (Set.to_countable _) (fun j _ => (measurable_pi_apply 0) (measurableSet_singleton _)))
  rw [measureReal_biUnion_finset (fun _ _ _ _ ne => path_disjoint marks ne) (fun z _ => ms z)] at mass
  rw [measureReal_biUnion_finset (f := forcedAtom marks visits) (fun _ _ _ _ ne => (path_disjoint marks ne).mono Set.inter_subset_left Set.inter_subset_left)
    (fun z _ => safe z)]
  apply (tangent_sum E (fun z => μ.real (pathAtom marks z)) (fun z => ((visits z).card:ℝ))
    (4*(1-a.toReal)) U p (fun _ => ENNReal.toReal_nonneg) (by linarith) hU hp mass mean).trans
  apply Finset.sum_le_sum
  intro z _
  have low := forced_path_lower a ha ap (fun j => marks ((List.ofFn z).take j.val)) z (visits z)
  apply le_trans _ low
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
  have e := ORRW.Theorem11.Coupling.retryCoinExponent a.toReal half a1 (2*(visits z).card)
  rw [pow_mul] at e
  convert e using 2
  push_cast
  ring

omit [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L] in
/-- On a prescribed path, two initial markings need first-proposal forcing
only at departures where their incident old-edge predicates can differ. -/
theorem forced_path_agrees {n : ℕ} (old other : List L → L → Bool)
    (visits : (Fin n → L) → Finset (Fin n)) (z : Fin n → L)
    (agree : ∀ j ∉ visits z, old ((List.ofFn z).take j.val) = other ((List.ofFn z).take j.val)) :
    forcedAtom old visits z ⊆ pathAtom old z ∩ pathAtom other z := by
  rintro v ⟨hz,hf⟩
  refine ⟨hz,?_⟩
  intro j _
  by_cases h : j ∈ visits z
  · exact forced_subset _ _ (hf j h)
  · have hj := hz j (Set.mem_univ _)
    change v j ∈ directionEvent (old ((List.ofFn z).take j.val)) (z j) at hj
    rwa [agree j h] at hj

open ORRW.FreshLatticeSymmetry
variable {d : ℕ}

def trail (x : Zd d) : List (Dir d) → Zd d × Finset (Sym2 (Zd d))
  | [] => (x,∅)
  | u :: us =>
    let next := x + stepVec u
    let rest := trail next us
    (rest.1, insert s(x,next) rest.2)

def edgeFrom (x : Zd d) (u : Dir d) : Sym2 (Zd d) := s(x,x+stepVec u)

/-- Current incident marks after following a direction prefix from zero.
Edges are unoriented and expressed in absolute lattice coordinates. -/
def latticeOld (H : Finset (Sym2 (Zd d))) (path : List (Dir d)) (u : Dir d) : Bool :=
  let z := trail 0 path
  decide (edgeFrom z.1 u ∈ H ∪ z.2)

def discrepancyVisits {n : ℕ} (H H' : Finset (Sym2 (Zd d))) (z : Fin n → Dir d) : Finset (Fin n) :=
  Finset.univ.filter (fun j =>
    let x := (trail 0 ((List.ofFn z).take j.val)).1
    ∃ u, ¬(edgeFrom x u ∈ H ↔ edgeFrom x u ∈ H'))

/-- Agreement of the two marked walks on the same direction path. The visit
cost only counts departures incident to an initial mark discrepancy. -/
theorem marked_jump_retry [NeZero d] {n : ℕ} (H H' : Finset (Sym2 (Zd d)))
    (a : ℝ≥0∞) (ha : a ≤ 1) (half : 1/2 ≤ a.toReal)
    (E : Finset (Fin n → Dir d)) (p U : ℝ) (hp : 0<p) (hU : 0≤U) :
    let μ := Measure.pi (fun _ : Fin n => rowLaw' (Dir d) a ha)
    p ≤ μ.real (⋃ z ∈ E,pathAtom (latticeOld H) z) →
    (∑ z ∈ E, μ.real (pathAtom (latticeOld H) z)*((discrepancyVisits H H' z).card:ℝ)) ≤ U →
    p*Real.exp (-(4*(1-a.toReal)*U/p)) ≤
      μ.real (⋃ z ∈ E,pathAtom (latticeOld H) z ∩ pathAtom (latticeOld H') z) := by
  intro μ mass mean
  apply (jump_path_retry a ha half (latticeOld H) (discrepancyVisits H H') E p U hp hU mass mean).trans
  apply measureReal_mono _ (measure_ne_top _ _)
  apply Set.iUnion_mono
  intro z
  apply Set.iUnion_mono
  intro _
  apply forced_path_agrees
  intro j outside
  funext u
  have agree : edgeFrom (trail 0 ((List.ofFn z).take j.val)).1 u ∈ H ↔
      edgeFrom (trail 0 ((List.ofFn z).take j.val)).1 u ∈ H' := by
    by_contra bad
    exact outside (Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,bad⟩)
  simp [latticeOld,agree]

/-- The cell occupied on a prescribed path immediately before departure `j`. -/
def departure {n : ℕ} (z : Fin n → Dir d) (j : Fin n) : Zd d :=
  (trail 0 ((List.ofFn z).take j.val)).1

/-- Summing the Green bounds over cells gives the visit budget used in
`marked_jump_retry`. Only departures at times 0 through n-1 are charged. -/
theorem marked_retry_of_cell_bounds [NeZero d] {n : ℕ} (H H' : Finset (Sym2 (Zd d)))
    (A : Finset (Zd d)) (g : Zd d → ℝ)
    (cover : ∀ x u, ¬(edgeFrom x u ∈ H ↔ edgeFrom x u ∈ H') → x ∈ A)
    (a : ℝ≥0∞) (ha : a ≤ 1) (half : 1/2 ≤ a.toReal)
    (E : Finset (Fin n → Dir d)) (p : ℝ) (hp : 0<p) :
    let μ := Measure.pi (fun _ : Fin n => rowLaw' (Dir d) a ha)
    let w := fun z : Fin n → Dir d => μ.real (pathAtom (latticeOld H) z)
    p ≤ μ.real (⋃ z ∈ E,pathAtom (latticeOld H) z) →
    (∀ x ∈ A, (∑ z, w z * (∑ j, if departure z j = x then (1:ℝ) else 0)) ≤ g x) →
    p*Real.exp (-(4*(1-a.toReal)*(∑ x ∈ A,g x)/p)) ≤
      μ.real (⋃ z ∈ E,pathAtom (latticeOld H) z ∩ pathAtom (latticeOld H') z) := by
  intro μ w mass green
  let occ (z : Fin n → Dir d) (x : Zd d) := ∑ j, if departure z j=x then (1:ℝ) else 0
  have occ0 (z x) : 0 ≤ occ z x := by dsimp [occ]; positivity
  have w0 (z) : 0 ≤ w z := ENNReal.toReal_nonneg
  have sum0 (x) : 0 ≤ ∑ z,w z*occ z x := Finset.sum_nonneg fun z _ => mul_nonneg (w0 z) (occ0 z x)
  have g0 := Finset.sum_nonneg (fun x hx => (sum0 x).trans (green x hx))
  apply marked_jump_retry H H' a ha half E p _ hp g0 mass
  have card (z : Fin n → Dir d) : ((discrepancyVisits H H' z).card:ℝ) ≤ ∑ x ∈ A,occ z x := by
    dsimp only [occ]
    rw [Finset.sum_comm,Finset.card_eq_sum_ones,Nat.cast_sum,discrepancyVisits,Finset.sum_filter]
    apply Finset.sum_le_sum
    intro j _
    by_cases hit : ∃ u, ¬(edgeFrom (departure z j) u ∈ H ↔ edgeFrom (departure z j) u ∈ H')
    · obtain ⟨u,hu⟩ := hit
      have mem := cover _ u hu
      have term := Finset.single_le_sum (s := A) (f := fun x => if departure z j=x then (1:ℝ) else 0)
        (fun x _ => by by_cases he : departure z j=x <;> simp [he]) mem
      change (if ∃ u, ¬(edgeFrom (departure z j) u ∈ H ↔ edgeFrom (departure z j) u ∈ H') then _ else _) ≤ _
      rw [if_pos ⟨u,hu⟩]
      simpa only [if_pos rfl,Nat.cast_one] using term
    · change (if ∃ u, ¬(edgeFrom (departure z j) u ∈ H ↔ edgeFrom (departure z j) u ∈ H') then _ else _) ≤ _
      rw [if_neg hit]
      positivity
  calc
    _ ≤ ∑ z ∈ E, w z * (∑ x ∈ A,occ z x) :=
      Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (card z) (w0 z))
    _ = ∑ x ∈ A, ∑ z ∈ E,w z*occ z x := by simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ _ := Finset.sum_le_sum (fun x hx => (Finset.sum_le_univ_sum_of_nonneg
      (f := fun z => w z*occ z x) (fun z => mul_nonneg (w0 z) (occ0 z x))).trans (green x hx))

#print axioms marked_retry_of_cell_bounds
#print axioms forced_path_agrees
#print axioms marked_jump_retry
#print axioms jump_path_retry
end ORRW.Theorem11.GridCoupling.GenuineJump
