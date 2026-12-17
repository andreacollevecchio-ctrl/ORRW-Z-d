import JumpRowOccupation
import LatticeJumpRestart

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11 ORRW.Theorem11.ProposalArrays ORRW.Theorem11.JumpClock ORRW.Theorem11.Coupling
open ORRW.Theorem11.GridCoupling.GenuineJump
variable {d : ℕ}

noncomputable def rowCoord (l : Fin d) (n : ℕ) (v : Fin n → JumpRow d) : ℝ := rowPosition n v l

theorem measurable_rowCoord (l : Fin d) (n : ℕ) : Measurable (rowCoord l n) := by
  letI : MeasurableSpace (JumpWord d) := ⊤
  letI : MeasurableSingletonClass (JumpWord d) := ⟨fun _ => trivial⟩
  exact (measurable_of_countable (fun p : JumpWord d => ((run (latticeTable d) (start0 d) p).1 l : ℝ))).comp
    (measurable_jumpRowHistory n)

private theorem first_count (s : State (Zd d) Unit) (ω : Stream d) :
    jumpCount (latticeTable d) s (firstWord s ω) ≤ 1 := by
  by_cases h : ∃ t, 1 ≤ jcAt (latticeTable d) s ω t
  · exact jcAt_genTime_le h
  · have empty : {t | 1 ≤ jcAt (latticeTable d) s ω t} = ∅ := by
      ext k; exact iff_of_false (fun hk => h ⟨k,hk⟩) id
    simp [firstWord,genTime,empty,prefixRows,jumpCount]

theorem rowDrive_bound (s : State (Zd d) Unit) (n : ℕ) (v : Fin n → JumpRow d) (l : Fin d) :
    |(rowDrive s n v).1 l - s.1 l| ≤ (n:ℤ) := by
  induction n with
  | zero => simp [rowDrive]
  | succ n ih =>
    let z := rowDrive s n (fun k => v k.castSucc)
    let ω := packRow (v (Fin.last n))
    have step := disp_le l (firstWord z ω) z
    have count := first_count z ω
    have one : |(rowDrive s (n+1) v).1 l-z.1 l| ≤ 1 := step.trans (by exact_mod_cast count)
    have add := abs_sub_le ((rowDrive s (n+1) v).1 l) (z.1 l) (s.1 l)
    have prev : |z.1 l-s.1 l| ≤ n := ih _
    push_cast
    linarith

theorem rowCoord_bound (l : Fin d) (n : ℕ) (v : Fin n → JumpRow d) : |rowCoord l n v|≤n := by
  have b := rowDrive_bound (start0 d) n v l
  rw [← run_rowHistory] at b
  have h : |rowPosition n v l|≤(n:ℤ) := by simpa [rowPosition,start0] using b
  unfold rowCoord; exact_mod_cast h

/-- A fresh restart uses the same future jump rows as the continuation.
Both walks begin the next departure at column zero of its row. -/
noncomputable def directJumpError (l : Fin d) (i j : ℕ) (v : Fin (i+j) → JumpRow d) : ℝ :=
  rowCoord l (i+j) v -
    (rowCoord l i (proposalPrefix i (by omega) v) + rowCoord l j (proposalSuffix i j le_rfl v))

theorem directJumpError_meas (l : Fin d) (i j : ℕ) : Measurable (directJumpError l i j) := by
  have mA : Measurable (proposalPrefix (A := JumpRow d) (N := i+j) i (Nat.le_add_right i j)) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have mB : Measurable (proposalSuffix (A := JumpRow d) i j le_rfl) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  exact (measurable_rowCoord l _).sub (((measurable_rowCoord l i).comp mA).add ((measurable_rowCoord l j).comp mB))

theorem directJumpError_bound (l : Fin d) (i j : ℕ) (v : Fin (i+j) → JumpRow d) :
    |directJumpError l i j v| ≤ 2*((i+j : ℕ):ℝ) := by
  unfold directJumpError
  apply (abs_sub ..).trans
  have add := abs_add (rowCoord l i (proposalPrefix i (by omega) v)) (rowCoord l j (proposalSuffix i j le_rfl v))
  have full := rowCoord_bound l (i+j) v
  push_cast at full ⊢
  linarith [rowCoord_bound l i (proposalPrefix i (by omega) v),rowCoord_bound l j (proposalSuffix i j le_rfl v)]

theorem directJump_marginals [NeZero d] (a : ℝ≥0∞) (ha : a≤1) (ap : 0<a) (l : Fin d) (i j : ℕ) :
    let μ := jumpRowsLaw d a ha (i+j)
    let X := rowCoord l (i+j)
    let U := rowCoord l i ∘ proposalPrefix (A := JumpRow d) i (Nat.le_add_right i j)
    let Y := rowCoord l j ∘ proposalSuffix (A := JumpRow d) i j le_rfl
    let Wl := fun n (ω : Stream d) => W d n ω l
    IdentDistrib X (Wl (i+j)) μ (law d a ha) ∧ IdentDistrib U (Wl i) μ (law d a ha) ∧
      IdentDistrib Y (Wl j) μ (law d a ha) ∧ IndepFun U Y μ := by
  let μ := jumpRowsLaw d a ha (i+j)
  let P := jumpRowsLaw d a ha i
  let Q := jumpRowsLaw d a ha j
  let A := proposalPrefix (A := JumpRow d) i (Nat.le_add_right i j)
  let B := proposalSuffix (A := JumpRow d) i j le_rfl
  have split : MeasurePreserving (fun v => (A v,B v)) μ (P.prod Q) :=
    proposalSplitLaw _ _ _ _ le_rfl
  have mA : Measurable A := measurable_fst.comp split.measurable
  have mB : Measurable B := measurable_snd.comp split.measurable
  have pmap : μ.map A = P := extension_prefix_law _ _
  have qmap : μ.map B = Q := suffix_block_law _ le_rfl
  have ind : IndepFun A B μ := by
    apply (indepFun_iff_map_prod_eq_prod_map_map mA.aemeasurable mB.aemeasurable).mpr
    rw [pmap,qmap]; exact split.map_eq
  let f := fun z : Zd d => (z l:ℝ)
  have mf : Measurable f := measurable_of_countable _
  have coord (k : ℕ) : IdentDistrib (rowCoord l k) (fun ω => W d k ω l) (jumpRowsLaw d a ha k) (law d a ha) :=
    (rowPosition_law a ha ap k).comp mf
  have left : IdentDistrib (rowCoord l i ∘ A) (rowCoord l i) μ P :=
    ⟨((measurable_rowCoord l i).comp mA).aemeasurable,(measurable_rowCoord l i).aemeasurable,
      by rw [← Measure.map_map (measurable_rowCoord l i) mA,pmap]⟩
  have right : IdentDistrib (rowCoord l j ∘ B) (rowCoord l j) μ Q :=
    ⟨((measurable_rowCoord l j).comp mB).aemeasurable,(measurable_rowCoord l j).aemeasurable,
      by rw [← Measure.map_map (measurable_rowCoord l j) mB,qmap]⟩
  exact ⟨coord _,left.trans (coord i),right.trans (coord j),ind.comp (measurable_rowCoord l i) (measurable_rowCoord l j)⟩

theorem directJumpRow_splice [NeZero d] (a : ℝ≥0∞) (ha : a≤1) (ap : 0<a) (l : Fin d) (i j : ℕ) :
    |Real.sqrt (variance d a ha (i+j) l) - Real.sqrt (variance d a ha i l+variance d a ha j l)| ≤
    Real.sqrt (∫ v,(directJumpError l i j v)^2 ∂jumpRowsLaw d a ha (i+j)) := by
  obtain ⟨hx,hu,hy,ind⟩ := directJump_marginals a ha ap l i j
  exact jump_stddev_of_coupling _ a ha l i j _ _ _ hx hu hy ind

def DirectJumpTail [NeZero d] (a : ℝ≥0∞) (ha : a≤1) (l : Fin d) (K H : ℝ) : Prop :=
  ∀ i j : ℕ, 1 ≤ i → 1 ≤ j →
    (jumpRowsLaw d a ha (i+j)).real {v | K*((i+j:ℕ):ℝ)^(0.06:ℝ) < |directJumpError l i j v|} ≤
      H/((i+j:ℕ):ℝ)^2

theorem stdRestart_of_directJumpTail [NeZero d] (a : ℝ≥0∞) (ha : a≤1) (ap : 0<a)
    (l : Fin d) (K H : ℝ) (hK : 0≤K) (hH : 0≤H) (tail : DirectJumpTail a ha l K H) :
    StdRestart (fun n => variance d a ha n l) (K+2*Real.sqrt H) := by
  intro i j hi hj
  exact (directJumpRow_splice a ha ap l i j).trans (restart_rms _ _ (directJumpError_meas l i j) _ _ _
    (by exact_mod_cast (show 1 ≤ i+j by omega)) hK hH (directJumpError_bound l i j) (tail i j hi hj))

/-- Scalar variance conclusion on the independent jump rows used for the marked
agreement estimate. All endpoint marginals and the prefix/suffix independence
have been discharged. -/
theorem variance_window_of_directJumpTail [NeZero d] (l : Fin d) (K H : ℝ) (hK : 0≤K) (hH : 0≤H) :
    ∃ (a₀ : ℝ≥0∞) (D : ℝ), 2⁻¹≤a₀ ∧ a₀<1 ∧ 0≤D ∧
      ∀ (a : ℝ≥0∞) (ha : a≤1), a₀≤a → DirectJumpTail a ha l K H →
        ∃ q : ℝ, 0.9/(d:ℝ)≤q ∧ q≤1.1/(d:ℝ) ∧ (a=1 → q=1/(d:ℝ)) ∧
          ∀ (n : ℕ) (k : Fin d), 1 ≤ n → |variance d a ha n k-n*q| ≤ D*(n:ℝ)^(0.56:ℝ) := by
  obtain ⟨a₀,D,h0,h1,D0,win⟩ := variance_window_of_restart (d := d) (K+2*Real.sqrt H) (by positivity)
  refine ⟨a₀,D,h0,h1,D0,?_⟩
  intro a ha low tail
  have ap : 0<a := lt_of_lt_of_le (by norm_num : (0:ℝ≥0∞)<2⁻¹) (h0.trans low)
  obtain ⟨q,hl,hr,one,rate⟩ := win a ha low l (stdRestart_of_directJumpTail a ha ap l K H hK hH tail)
  refine ⟨q,hl,hr,one,?_⟩
  intro n k hn
  have eq : variance d a ha n k = variance d a ha n l := ORRW.NearestNeighbourVariance.diag_eq (fresh_tickLaw_symm a ha) n l k
  rw [eq]; exact rate n hn

#print axioms rowDrive_bound
#print axioms directJumpRow_splice
#print axioms stdRestart_of_directJumpTail
#print axioms variance_window_of_directJumpTail
end ORRW.FreshLatticeSymmetry.NN
