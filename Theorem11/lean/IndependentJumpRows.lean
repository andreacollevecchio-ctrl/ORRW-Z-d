import LatticeStoppedProposalLaw
import GenuineJumpPathRetry
import Mathlib.Probability.IdentDistrib

/-! Equality in law of the complete consumed proposal history for a single
chronological proposal stream and for a fresh proposal stream at each jump. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11.ProposalArrays ORRW.Theorem11.JumpClock ORRW.Theorem11.JumpClock.Interleaving
open ORRW.Theorem11.GridCoupling ORRW.Theorem11.GridCoupling.GenuineJump
variable {d : ℕ}
local notation "T" => latticeTable d
local notation "s₀" => start0 d
abbrev TickRow (d : ℕ) := Rows Unit (Dir d)
abbrev JumpRow (d : ℕ) := Row (Dir d)
abbrev JumpWord (d : ℕ) := List (TickRow d)

local instance : MeasurableSpace (JumpWord d) := ⊤
local instance : MeasurableSingletonClass (JumpWord d) := ⟨fun _ => trivial⟩

def packRow (v : JumpRow d) : Stream d := fun k _ => v k

theorem measurable_packRow : Measurable (packRow (d := d)) :=
  measurable_pi_lambda _ fun k => measurable_pi_lambda _ fun _ => measurable_pi_apply k

/-- The single-type proposal law represented by one infinite row of label/coin pairs. -/
theorem packRow_preserving [NeZero d] (a : ℝ≥0∞) (ha : a≤1) :
    MeasurePreserving (packRow (d := d)) (rowLaw' (Dir d) a ha) (law d a ha) := by
  let ν := proposalLaw (L := Dir d) a ha
  let embed := fun p : Dir d × Bool => fun _ : Unit => p
  have m : MeasurePreserving embed ν (tickLaw Unit (Dir d) a ha) :=
    MeasurePreserving.symm _ (measurePreserving_funUnique ν Unit)
  refine ⟨measurable_packRow,?_⟩
  apply Measure.eq_infinitePi
  intro F U mU
  rw [Measure.map_apply measurable_packRow (MeasurableSet.pi F.countable_toSet mU)]
  have eq : packRow ⁻¹' Set.pi (F : Set ℕ) U = Set.pi (F : Set ℕ) (fun k => embed ⁻¹' U k) := by
    ext v; rfl
  rw [eq,Measure.infinitePi_pi _ (fun k hk => m.measurable (mU k hk))]
  exact Finset.prod_congr rfl fun k hk => m.measure_preimage (mU k hk).nullMeasurableSet

theorem prefixRows_add (ω : Stream d) (k t : ℕ) :
    prefixRows ω (k+t) = prefixRows ω k ++ prefixRows (shiftRows k ω) t := by
  induction t with
  | zero => simp [prefixRows]
  | succ t ih =>
    rw [Nat.add_succ]
    simp only [prefixRows,List.range_succ,List.map_append,List.map_cons,List.map_nil] at ih ⊢
    rw [ih]; simp [shiftRows]

private theorem jc_split (s : State (Zd d) Unit) (ω : Stream d) (k t : ℕ) :
    jcAt T s ω (k+t) = jcAt T s ω k +
      jcAt T (run T s (prefixRows ω k)) (shiftRows k ω) t := by
  simp only [jcAt,prefixRows_add,jumpCount_append]

private theorem attained_split (s : State (Zd d) Unit) (ω : Stream d) (i j : ℕ)
    (hi : ∃ t, i ≤ jcAt T s ω t) (hall : ∃ t, i+j ≤ jcAt T s ω t) :
    let k := genTime T s ω i
    let z := run T s (prefixRows ω k)
    genTime T s ω (i+j) = k + genTime T z (shiftRows k ω) j := by
  intro k z
  let m := genTime T s ω (i+j)
  have kk : jcAt T s ω k = i := le_antisymm (jcAt_genTime_le hi) (genTime_spec hi).1
  have hm := (genTime_spec hall).1
  change i+j ≤ jcAt T s ω m at hm
  have km : k ≤ m := Nat.sInf_le (s := {t | i ≤ jcAt T s ω t}) ((Nat.le_add_right i j).trans hm)
  have eq : k+(m-k)=m := by omega
  have split (t) : jcAt T s ω (k+t) = i + jcAt T z (shiftRows k ω) t := by
    rw [jc_split,kk]
  have late : j ≤ jcAt T z (shiftRows k ω) (m-k) := by
    rw [← eq, split] at hm; omega
  let l := genTime T z (shiftRows k ω) j
  have le : l ≤ m-k := Nat.sInf_le (s := {t | j ≤ jcAt T z (shiftRows k ω) t}) late
  have yes : j ≤ jcAt T z (shiftRows k ω) l := (genTime_spec ⟨_,late⟩).1
  have reach : i+j ≤ jcAt T s ω (k+l) := by rw [split]; omega
  have earlier : m ≤ k+l := Nat.sInf_le (s := {t | i+j ≤ jcAt T s ω t}) reach
  change m=k+l
  omega

noncomputable def firstWord (s : State (Zd d) Unit) (ω : Stream d) : JumpWord d :=
  prefixRows ω (genTime T s ω 1)

private theorem measurable_prefixCount (t : ℕ) : Measurable (fun ω : Stream d => prefixRows ω t) := by
  have m : Measurable (fun v : Fin t → TickRow d => List.ofFn v) := measurable_of_countable _
  exact (show (fun ω : Stream d => prefixRows ω t) = _ by funext ω; exact prefixRows_eq t ω) ▸
    m.comp (measurable_restr t)

private theorem measurable_prefix_at {f : Stream d → ℕ} (mf : Measurable f) :
    Measurable (fun ω => prefixRows ω (f ω)) := by
  have m : Measurable (fun p : Stream d × ℕ => prefixRows p.1 p.2) :=
    measurable_from_prod_countable fun t => measurable_prefixCount t
  exact m.comp (measurable_id.prodMk mf)

theorem measurable_spent (i : ℕ) : Measurable (spent (d := d) i) :=
  measurable_prefix_at (measurable_genTime s₀ i)

noncomputable def appendJump (p : JumpWord d) (ω : Stream d) : JumpWord d :=
  p ++ firstWord (run T s₀ p) ω

private theorem measurable_appendJump : Measurable (Function.uncurry (appendJump (d := d))) := by
  suffices h : Measurable (fun z : Stream d × JumpWord d => appendJump z.2 z.1) from h.comp measurable_swap
  apply measurable_from_prod_countable
  intro p
  have m : Measurable (fun q : JumpWord d => p++q) := measurable_of_countable _
  exact m.comp (measurable_prefix_at (measurable_genTime (run T s₀ p) 1))

theorem spent_succ [NeZero d] (a : ℝ≥0∞) (ha : a≤1) (ap : 0<a) (n : ℕ) :
    ∀ᵐ ω ∂law d a ha, spent (n+1) ω = appendJump (spent n ω) (unread n ω) := by
  filter_upwards [jump_times_finite a ha ap] with ω reachable
  have step := attained_split s₀ ω n 1 (reachable _ _) (reachable _ _)
  simp only [spent,cut,appendJump,firstWord,unread]
  rw [step,prefixRows_add]

/-- The finite word of consumed ticks, obtained by starting a new row after
each accepted proposal and carrying the marked state to the next jump. -/
noncomputable def jumpRowHistory : (n : ℕ) → (Fin n → JumpRow d) → JumpWord d
  | 0, _ => []
  | n+1, v => appendJump (jumpRowHistory n (fun j => v j.castSucc)) (packRow (v (Fin.last n)))

theorem measurable_jumpRowHistory (n : ℕ) : Measurable (jumpRowHistory (d := d) n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact measurable_appendJump.comp ((ih.comp (measurable_pi_lambda _ fun j => measurable_pi_apply j.castSucc)).prodMk
      (measurable_packRow.comp (measurable_pi_apply (Fin.last n))))

noncomputable abbrev jumpRowsLaw (d : ℕ) [NeZero d] (a : ℝ≥0∞) (ha : a≤1) (n : ℕ) :=
  Measure.pi (fun _ : Fin n => rowLaw' (Dir d) a ha)

/-- The joint law includes rejected proposals, the last accepted proposal
and the entire observed history, at every finite genuine-jump horizon. -/
theorem jumpRowHistory_law [NeZero d] (a : ℝ≥0∞) (ha : a≤1) (ap : 0<a) (n : ℕ) :
    IdentDistrib (jumpRowHistory n) (spent n) (jumpRowsLaw d a ha n) (law d a ha) := by
  let P := law d a ha
  let ν := rowLaw' (Dir d) a ha
  refine ⟨(measurable_jumpRowHistory n).aemeasurable,(measurable_spent n).aemeasurable,?_⟩
  induction n with
  | zero =>
    have eq : spent (d := d) 0 = fun _ => [] := by
      funext ω; have h : cut 0 ω = 0 := Nat.le_zero.mp (Nat.sInf_le (s := {t | 0 ≤ jcAt T s₀ ω t}) (Nat.zero_le _))
      simp [spent,h,prefixRows]
    simp [eq,jumpRowHistory,Measure.map_const]
  | succ n ih =>
    let Φ := Function.uncurry (appendJump (d := d))
    have mΦ : Measurable Φ := measurable_appendJump
    have mx := measurable_jumpRowHistory (d := d) n
    have mw := measurable_spent (d := d) n
    have mu := measurable_unread (d := d) n
    have mp := packRow_preserving (d := d) a ha
    have pair := (indepFun_iff_map_prod_eq_prod_map_map mw.aemeasurable mu.aemeasurable).mp
      (spent_indep_unread a ha ap n)
    rw [(unread_preserving a ha ap n).map_eq] at pair
    let π := jumpRowsLaw d a ha n
    let F := Prod.map (jumpRowHistory (d := d) n) (packRow (d := d))
    have mF : Measurable F := mx.prodMap mp.measurable
    have step : (fun v : (Fin n → JumpRow d) × JumpRow d => jumpRowHistory (n+1) (snocM v.1 v.2))
        = Φ ∘ F := by
      funext v; simp [jumpRowHistory,snocM_init,snocM,Φ,F,Function.comp_def,Function.uncurry]
    change (Measure.pi (fun _ : Fin (n+1) => ν)).map _ = _
    rw [← map_snocM ν n,Measure.map_map (measurable_jumpRowHistory _) (measurable_snocM _)]
    change (π.prod ν).map (fun v => jumpRowHistory (n+1) (snocM v.1 v.2)) = _
    rw [step,← Measure.map_map mΦ mF,← Measure.map_prod_map π ν mx mp.measurable,mp.map_eq,ih,← pair]
    rw [Measure.map_map mΦ (mw.prodMk mu)]
    apply Measure.map_congr
    exact (spent_succ a ha ap n).mono fun ω h => h.symm

noncomputable def rowPosition (n : ℕ) (v : Fin n → JumpRow d) : Zd d :=
  (run T s₀ (jumpRowHistory n v)).1

theorem rowPosition_law [NeZero d] (a : ℝ≥0∞) (ha : a≤1) (ap : 0<a) (n : ℕ) :
    IdentDistrib (rowPosition n) (Wpos d n) (jumpRowsLaw d a ha n) (law d a ha) := by
  let f := fun p : JumpWord d => (run T s₀ p).1
  have m : Measurable f := measurable_of_countable _
  have eq : Wpos d n = f ∘ spent n := by funext ω; exact congrArg Prod.fst (state_of_spent n ω)
  rw [eq]
  exact (jumpRowHistory_law a ha ap n).comp m

#print axioms packRow_preserving
#print axioms spent_succ
#print axioms jumpRowHistory_law
#print axioms rowPosition_law
end ORRW.FreshLatticeSymmetry.NN
