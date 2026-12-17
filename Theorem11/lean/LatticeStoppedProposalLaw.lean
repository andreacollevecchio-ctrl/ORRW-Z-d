import LatticeJumpCalibration
import PredictableProposalInterleaving

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped ENNReal Classical Topology
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11.ProposalArrays ORRW.Theorem11.JumpClock ORRW.Theorem11.JumpClock.Interleaving
variable {d : ℕ}
local notation "Row" => Rows Unit (Dir d)

def shiftRows (t : ℕ) (ω : ℕ → α) : ℕ → α := fun k => ω (t+k)

private theorem measurable_shift {α : Type*} [MeasurableSpace α] (t : ℕ) :
    Measurable (shiftRows (α := α) t) := measurable_pi_lambda _ fun _ => measurable_pi_apply _

private theorem shift_mp {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (t : ℕ) :
    let P := Measure.infinitePi (fun _ : ℕ => ν)
    MeasurePreserving (shiftRows t) P P := by
  intro P
  induction t with
  | zero => rw [show shiftRows (α := α) 0 = id by funext ω k; simp [shiftRows]]; exact MeasurePreserving.id P
  | succ t ih =>
    have snd : MeasurePreserving Prod.snd (ν.prod P) P := ⟨measurable_snd,by simp⟩
    have one := snd.comp (measurePreserving_headTail ν)
    have eq : shiftRows (α := α) (t+1) = (Prod.snd ∘ headTail) ∘ shiftRows t := by
      funext ω k; change ω (t+1+k) = ω (t+(k+1)); congr 1; omega
    rw [eq]; exact one.comp ih

private theorem coin_mass [NeZero d] (a : ℝ≥0∞) (ha : a ≤ 1) :
    tickLaw Unit (Dir d) a ha {r | (r ()).2 = true} = a := by
  let U := (PMF.uniformOfFintype (Dir d)).toMeasure
  let β := (PMF.bernoulli a ha).toMeasure
  have snd : MeasurePreserving Prod.snd (U.prod β) β :=
    ⟨measurable_snd,by rw [Measure.map_snd_prod,measure_univ,one_smul]⟩
  have mp := snd.comp (ORRW.Theorem11.Coupling.coordinateLaw (U.prod β) ())
  have eq := mp.measure_preimage (measurableSet_singleton true).nullMeasurableSet
  exact eq.trans (by rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),PMF.bernoulli_apply]; rfl)

private theorem future_passes [NeZero d] (a : ℝ≥0∞) (ha : a ≤ 1) (ap : 0<a) :
    ∀ᵐ ω ∂law d a ha, ∀ t : ℕ, ∃ k ≥ t, (ω k ()).2 = true := by
  let ν := tickLaw Unit (Dir d) a ha
  let P := law d a ha
  let B : Set Row := {r | (r ()).2=true}ᶜ
  let F : Set (Stream d) := {ω | ∀ k, ω k ∈ B}
  have mb : MeasurableSet B := (Set.to_countable _).measurableSet
  have mf : MeasurableSet F := ms_forall fun k => (measurable_pi_apply k) mb
  have mass : ν B=1-a := by
    rw [show ν B = ν {r | (r ()).2=true}ᶜ from rfl,measure_compl (Set.to_countable _).measurableSet
      (measure_ne_top _ _),measure_univ,coin_mass]
  have bsmall : 1-a < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero ap.ne'
  have P0 : P F=0 := by
    apply nonpos_iff_eq_zero.mp
    apply ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one bsmall)
    apply Eventually.of_forall
    intro n
    have sub : F ⊆ ORRW.Theorem11.GridCoupling.misses B n := fun w h k _ => h k
    exact (measure_mono sub).trans_eq (by change Measure.infinitePi (fun _ : ℕ => ν) _ = _; rw [ORRW.Theorem11.GridCoupling.missLaw ν B mb,mass])
  apply ae_all_iff.mpr
  intro t
  have zero := (shift_mp ν t).measure_preimage mf.nullMeasurableSet
  rw [show Measure.infinitePi (fun _ : ℕ => ν) F = 0 from P0] at zero
  apply ae_iff.mpr
  apply measure_mono_null _ zero
  intro w no k
  exact fun yes => no ⟨t+k,by omega,yes⟩

private theorem count_succ (s : State (Zd d) Unit) (ω : Stream d) (t : ℕ) :
    jcAt (latticeTable d) s ω (t+1) = jcAt (latticeTable d) s ω t +
      jump (vertex (run (latticeTable d) s (prefixRows ω t)))
        (vertex (tick (latticeTable d) (ω t) (run (latticeTable d) s (prefixRows ω t)))) := by
  simp [jcAt,prefixRows,List.range_succ,jumpCount_append,jumpCount]

/-- All jump indices are attained, simultaneously, from any initial marks. -/
theorem jump_times_finite [NeZero d] (a : ℝ≥0∞) (ha : a ≤ 1) (ap : 0<a) :
    ∀ᵐ ω ∂law d a ha, ∀ (s : State (Zd d) Unit) (n : ℕ), ∃ t, n ≤ jcAt (latticeTable d) s ω t := by
  filter_upwards [future_passes a ha ap] with ω often
  intro s n
  have mono : Monotone (jcAt (latticeTable d) s ω) :=
    monotone_nat_of_le_succ fun t => by rw [count_succ]; omega
  induction n with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨k,hk,pass⟩ := often t
    have moved : jump (vertex (run (latticeTable d) s (prefixRows ω k)))
        (vertex (tick (latticeTable d) (ω k) (run (latticeTable d) s (prefixRows ω k))))=1 := by
      let z := run (latticeTable d) s (prefixRows ω k)
      let l := (ω k ()).1
      have pos : (tick (latticeTable d) (ω k) z).1 = z.1 + stepVec l := by
        simp [tick,localTick,latticeTable,l,pass]
      apply if_neg
      intro e
      have h := congrArg (fun v : Zd d × Unit => v.1) e
      change z.1 = (tick (latticeTable d) (ω k) z).1 at h
      rw [pos] at h
      exact stepVec_ne_zero l (by simpa using h.symm)
    refine ⟨k+1,?_⟩
    rw [count_succ,moved]
    exact Nat.add_le_add_right (ht.trans (mono hk)) 1

private def cylinderTail (p : List Row) (B : Set (Stream d)) : Set (Stream d) :=
  {ω | prefixRows ω p.length = p ∧ shiftRows p.length ω ∈ B}

private theorem cylinderTail_cons (r : Row) (p : List Row) (B : Set (Stream d)) :
    cylinderTail (r::p) B = headTail ⁻¹' ({r} ×ˢ cylinderTail p B) := by
  ext ω
  change (prefixRows ω (p.length+1) = r::p ∧ shiftRows (p.length+1) ω ∈ B) ↔ _
  rw [show prefixRows ω (p.length+1) = ω 0 :: prefixRows (fun k => ω (k+1)) p.length by
    simp [prefixRows,List.range_succ_eq_map,Function.comp_def]]
  have sh : shiftRows (p.length+1) ω = shiftRows p.length (fun k => ω (k+1)) := by
    funext k; exact congrArg ω (by omega : p.length+1+k = p.length+k+1)
  simp [sh,cylinderTail,headTail,and_assoc]

private theorem cylinderTail_law (ν : Measure Row) [IsProbabilityMeasure ν] (p : List Row)
    (B : Set (Stream d)) (mb : MeasurableSet B) :
    let P := Measure.infinitePi (fun _ : ℕ => ν)
    MeasurableSet (cylinderTail p B) ∧ P (cylinderTail p B) = (p.map (fun r => ν {r})).prod * P B := by
  intro P
  induction p with
  | nil =>
    have eq : cylinderTail ([] : List Row) B = B := by
      ext ω
      have eqω : shiftRows 0 ω = ω := by funext k; simp [shiftRows]
      simpa only [cylinderTail,Set.mem_setOf_eq,List.length_nil,eqω,true_and] using
        (show (prefixRows ω 0 = [] ∧ ω ∈ B) ↔ ω ∈ B by simp [prefixRows])
    simpa only [eq,List.map_nil,List.prod_nil,one_mul,and_true] using mb
  | cons r p ih =>
    rw [cylinderTail_cons]
    have meas := (measurableSet_singleton r).prod ih.1
    refine ⟨measurable_headTail meas,?_⟩
    rw [(measurePreserving_headTail ν).measure_preimage meas.nullMeasurableSet,Measure.prod_prod,ih.2]
    simp [mul_assoc]

local notation "T" => latticeTable d
local notation "s₀" => start0 d
noncomputable abbrev cut (i : ℕ) (ω : Stream d) := genTime T s₀ ω i
noncomputable def unread (i : ℕ) (ω : Stream d) := shiftRows (cut i ω) ω

private def Terminal (i : ℕ) (p : List Row) : Prop :=
  i ≤ jumpCount T s₀ p ∧ ∀ t < p.length, jumpCount T s₀ (p.take t) < i

private theorem prefix_take (ω : Stream d) {m t : ℕ} (ht : t ≤ m) :
    (prefixRows ω m).take t = prefixRows ω t := by
  apply List.ext_getElem <;> simp [prefixRows,ht,Nat.min_eq_left ht]

private theorem cut_word (ω : Stream d) (i : ℕ) (reached : ∃ t, i ≤ jcAt T s₀ ω t) :
    Terminal i (prefixRows ω (cut i ω)) := by
  obtain ⟨hi,first⟩ := genTime_spec reached
  refine ⟨hi,?_⟩
  intro t ht
  have lt : t < cut i ω := by simpa [prefixRows] using ht
  rw [prefix_take ω lt.le]
  exact first t lt

private theorem cut_eq_length {ω : Stream d} {i : ℕ} {p : List Row}
    (hp : Terminal i p) (eq : prefixRows ω p.length = p) : cut i ω = p.length := by
  have yes : i ≤ jcAt T s₀ ω p.length := by simpa [jcAt,eq] using hp.1
  have le : cut i ω ≤ p.length := Nat.sInf_le (s := {t | i ≤ jcAt T s₀ ω t}) yes
  apply le_antisymm le
  by_contra! lt
  have first := (genTime_spec (show ∃ t, i ≤ jcAt T s₀ ω t from ⟨_,yes⟩)).1
  have before := hp.2 _ lt
  rw [← eq,prefix_take ω lt.le] at before
  exact (not_lt_of_ge first) before

theorem measurable_genTime (s : State (Zd d) Unit) (i : ℕ) :
    Measurable (fun ω : Stream d => genTime T s ω i) := by
  let τ := fun ω : Stream d => genTime T s ω i
  refine measurable_to_countable' fun t => ?_
  let E (t : ℕ) := {ω : Stream d | i ≤ jcAt T s ω t}
  have ms (t) : MeasurableSet (E t) := measurableSet_le measurable_const (by
    have eq : (fun ω : Stream d => jcAt T s ω t) =
        (fun v : Fin t → Row => jumpCount T s (List.ofFn v)) ∘ restr t := by
      funext ω; simp [jcAt,prefixRows_eq]
    rw [eq]; exact (measurable_of_countable _).comp (measurable_restr t))
  have eq : τ ⁻¹' {t} =
      (E t ∩ ⋂ k : Fin t, (E k)ᶜ) ∪ (if t=0 then (⋃ k,E k)ᶜ else ∅) := by
    ext ω
    by_cases yes : ∃ k, i ≤ jcAt T s ω k
    · have spec := genTime_spec yes
      have ne : ω ∈ ⋃ k,E k := Set.mem_iUnion.mpr yes
      simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_union,Set.mem_inter_iff,Set.mem_iInter]
      have no : ω ∉ (if t=0 then (⋃ k,E k)ᶜ else ∅) := by
        split_ifs
        · exact fun h => h ne
        · exact id
      rw [or_iff_left no]
      constructor
      · rintro rfl
        exact ⟨spec.1,fun k => Nat.not_le.mpr (spec.2 k k.isLt)⟩
      · rintro ⟨hit,minimal⟩
        apply le_antisymm (Nat.sInf_le (s := {k | i ≤ jcAt T s ω k}) hit)
        exact Nat.le_of_not_gt (fun h => minimal ⟨_,h⟩ spec.1)
    · have eq0 : τ ω=0 := by
        have empty : {k | i ≤ jcAt T s ω k} = ∅ := by
          ext k; exact iff_of_false (fun h => yes ⟨k,h⟩) id
        simp [τ,genTime,empty]
      have no (k) : ω ∉ E k := fun h => yes ⟨k,h⟩
      by_cases ht : t=0 <;> simp [ht,eq0,no,eq_comm]
  rw [eq]
  apply (MeasurableSet.inter (ms _) (MeasurableSet.iInter fun k => (ms _).compl)).union
  split_ifs
  · exact (MeasurableSet.iUnion ms).compl
  · exact MeasurableSet.empty

theorem measurable_unread (i : ℕ) : Measurable (unread (d := d) i) := by
  have m : Measurable (fun p : Stream d × ℕ => shiftRows p.2 p.1) :=
    measurable_from_prod_countable fun k => measurable_shift k
  exact m.comp (measurable_id.prodMk (measurable_genTime s₀ i))

/-- The complete observed proposal history through the indicated genuine jump. -/
noncomputable def spent (i : ℕ) (ω : Stream d) := prefixRows ω (cut i ω)

local instance : MeasurableSpace (List Row) := ⊤
local instance : MeasurableSingletonClass (List Row) := ⟨fun _ => trivial⟩

private abbrev Hist (d i : ℕ) (U : Set (List (Rows Unit (Dir d)))) :=
  {p : List (Rows Unit (Dir d)) // Terminal i p ∧ p ∈ U}

private noncomputable def histMass (ν : Measure Row) (i : ℕ) (U : Set (List (Rows Unit (Dir d)))) : ℝ≥0∞ :=
  ∑' p : Hist d i U, (p.val.map (fun r => ν {r})).prod

private theorem stopped_factor [NeZero d] (a : ℝ≥0∞) (ha : a ≤ 1) (ap : 0<a)
    (i : ℕ) (U : Set (List (Rows Unit (Dir d)))) (B : Set (Stream d)) (mb : MeasurableSet B) :
    let P := law d a ha
    P ((spent i ⁻¹' U) ∩ (unread i ⁻¹' B)) = histMass (tickLaw Unit (Dir d) a ha) i U * P B := by
  intro P
  let ν := tickLaw Unit (Dir d) a ha
  have cover : (((spent i ⁻¹' U) ∩ (unread i ⁻¹' B)) : Set (Stream d)) =ᵐ[P]
      ⋃ p : Hist d i U, cylinderTail p.val B := by
    filter_upwards [jump_times_finite a ha ap] with ω reaches
    have reach := reaches s₀ i
    apply propext
    constructor
    · rintro ⟨hu,hb⟩
      let w := prefixRows ω (cut i ω)
      have len : w.length = cut i ω := by simp [w,prefixRows]
      refine Set.mem_iUnion.mpr ⟨⟨w,cut_word ω i reach,?_⟩,?_⟩
      · exact hu
      · change prefixRows ω w.length = w ∧ shiftRows w.length ω ∈ B
        exact len.symm ▸ (show prefixRows ω (cut i ω) = w ∧ shiftRows (cut i ω) ω ∈ B from ⟨rfl,hb⟩)
    · intro h
      obtain ⟨p,hp⟩ := Set.mem_iUnion.mp h
      obtain ⟨eqw,tail⟩ := hp
      have tm := cut_eq_length p.property.1 eqw
      constructor
      · change prefixRows ω (cut i ω) ∈ U
        rw [tm,eqw]; exact p.property.2
      · change shiftRows (cut i ω) ω ∈ B
        rwa [tm]
  have disj : Pairwise (fun p q : Hist d i U => Disjoint (cylinderTail p.val B) (cylinderTail q.val B)) := by
    intro p q ne
    apply Set.disjoint_left.mpr
    intro ω hp hq
    have len := (cut_eq_length p.property.1 hp.1).symm.trans (cut_eq_length q.property.1 hq.1)
    exact ne (Subtype.ext (hp.1.symm.trans ((congrArg (prefixRows ω) len).trans hq.1)))
  rw [measure_congr cover,measure_iUnion disj (fun p => (cylinderTail_law ν p.val B mb).1)]
  change (∑' p : Hist d i U, Measure.infinitePi (fun _ : ℕ => ν) (cylinderTail p.val B)) = _
  simp_rw [(cylinderTail_law ν _ B mb).2]
  exact ENNReal.tsum_mul_right

private theorem stopped_product [NeZero d] (a : ℝ≥0∞) (ha : a ≤ 1) (ap : 0<a)
    (i : ℕ) (U : Set (List (Rows Unit (Dir d)))) (B : Set (Stream d)) (mb : MeasurableSet B) :
    let P := law d a ha
    P ((spent i ⁻¹' U) ∩ (unread i ⁻¹' B)) = P (spent i ⁻¹' U) * P B := by
  intro P
  have base := stopped_factor a ha ap i U Set.univ MeasurableSet.univ
  simp only [Set.preimage_univ,Set.inter_univ,measure_univ,mul_one] at base
  rw [base]
  exact stopped_factor a ha ap i U B mb

/-- The proposal stream after a genuine jump has the original product law. -/
theorem unread_preserving [NeZero d] (a : ℝ≥0∞) (ha : a ≤ 1) (ap : 0<a) (i : ℕ) :
    MeasurePreserving (unread (d := d) i) (law d a ha) (law d a ha) := by
  refine ⟨measurable_unread i,?_⟩
  ext B mb
  rw [Measure.map_apply (measurable_unread i) mb]
  simpa using stopped_product a ha ap i Set.univ B mb

/-- The unread proposals are independent of every event determined by the entire
observed proposal word, including the exit row and all its marks. -/
theorem spent_indep_unread [NeZero d] (a : ℝ≥0∞) (ha : a ≤ 1) (ap : 0<a) (i : ℕ) :
    IndepFun (spent (d := d) i) (unread i) (law d a ha) := by
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro U B _ mb
  rw [(unread_preserving a ha ap i).measure_preimage mb.nullMeasurableSet]
  exact stopped_product a ha ap i U B mb

theorem state_of_spent (i : ℕ) (ω : Stream d) :
    genState T s₀ ω i = run T s₀ (spent i ω) := by
  by_cases hits : ∃ t, i ≤ jcAt T s₀ ω t
  · simp [genState,hits,spent,cut]
  · have empty : {k | i ≤ jcAt T s₀ ω k} = ∅ := by
      ext k; exact iff_of_false (fun h => hits ⟨k,h⟩) id
    simp [genState,hits,spent,cut,genTime,empty,prefixRows,run]

/-- The jump position is independent of the proposal stream available for a fresh restart. -/
theorem jump_indep_unread [NeZero d] (a : ℝ≥0∞) (ha : a ≤ 1) (ap : 0<a) (i : ℕ) :
    IndepFun (Wpos d i) (unread i) (law d a ha) := by
  let proj := fun p : List Row => (run T s₀ p).1
  have mp : Measurable proj := measurable_of_countable _
  have eq : Wpos d i = proj ∘ spent i := by
    funext ω; exact congrArg Prod.fst (state_of_spent i ω)
  rw [eq]
  exact (spent_indep_unread a ha ap i).comp mp measurable_id

#print axioms spent_indep_unread
#print axioms state_of_spent
#print axioms jump_times_finite
#print axioms unread_preserving
#print axioms jump_indep_unread
end ORRW.FreshLatticeSymmetry.NN
