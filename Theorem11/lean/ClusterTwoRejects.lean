import ClusterExcess
import MarkedReturnBound

/-! Two rejected proposals at a fresh entrance while both corresponding
edges of the marked walk are already old. The comparator is the original
fresh walk on the same rows, not a newly coupled path. -/
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
set_option maxHeartbeats 1000000
open ProposalArrays PathMaximum TypeSynchronization
variable {d : ℕ} {L : Type*}

def falseRow (l : L) : Rows Unit L := fun _ => (l,false)

theorem two_rejections_offset (T : Table (Cell d) Unit L)
    (l : L) (x v : Cell d) (M : Marks (Cell d) Unit)
    (edge : T () l = some (v,()))
    (first : s(((0:Cell d),()),(v,())) ∈ M)
    (second : s((v,()),(v+v,())) ∈ M) :
    recordedOffset T (x,(),M) [falseRow l,falseRow l] 2 = v+v := by
  let E : Sym2 (Cell d × Unit) := s(((0:Cell d),()),(v,()))
  let M' := (insert E M).image (Sym2.map (fun u : Cell d × Unit => (u.1-v,u.2)))
  have hfirst : E ∈ M := first
  have hM' : E ∈ M' := by
    apply Finset.mem_image.mpr
    refine ⟨s((v,()),(v+v,())), Finset.mem_insert_of_mem second, ?_⟩
    simp [E]
  have eqM : M' = M.image (Sym2.map (fun u : Cell d × Unit => (u.1-v,u.2))) := by
    unfold M'
    rw [Finset.insert_eq_of_mem hfirst]
  have tick1 : tick T (falseRow l) (x,(),M) = (x+v,(),M') := by
    rw [eqM]
    simp [tick,localTick,falseRow,edge,first]
    ext z
    simp only [Finset.mem_image]
  have tick2 : (tick T (falseRow l) (x+v,(),M')).1 = (x+v)+v := by
    change s(((0:Cell d),()),(v,())) ∈ M' at hM'
    simp [tick,localTick,falseRow,edge,hM']
  have fresh : tick T (falseRow l) ((0:Cell d),(),(∅ : Marks (Cell d) Unit)) = (0,(),∅) := by
    simp [tick,localTick,falseRow,edge]
  unfold recordedOffset pos
  simp only [List.take_succ_cons, List.take_zero, run,List.foldl_cons,List.foldl_nil,tick1,
    tick2,fresh, sub_zero]
  abel

/-- Mass of a specified padded row at the unique type. -/
theorem singleton_unit_tickLaw [Fintype L] [Nonempty L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (a : ℝ≥0∞) (ha : a ≤ 1) (l : L) (b : Bool) :
    tickLaw Unit L a ha {fun _ => (l,b)} =
      (Fintype.card L : ℝ≥0∞)⁻¹ * (if b then a else 1-a) := by
  have eq : ({fun _ : Unit => (l,b)} : Set (Rows Unit L)) =
      Set.pi Set.univ (fun _ : Unit => ({l} : Set L) ×ˢ ({b} : Set Bool)) := by
    ext w
    simp only [Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · rintro rfl i; simp
    · intro h
      funext i
      exact Prod.ext ((h i).1) ((h i).2)
  rw [eq, tickLaw, Measure.pi_pi]
  simp only [Measure.prod_prod,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply,PMF.bernoulli_apply,Finset.univ_unique,Finset.prod_singleton]
  cases b <;> rfl

/-- The exact two-row event beats the weak budget at m=4 for a=1/2.
This calculation alone does not assert cluster reachability or clock survival. -/
theorem two_rejections_mass_budget :
    (4:ℝ)^(-7:ℝ) < ((1-(1/2:ℝ))/16)^2 := by
  rw [Real.rpow_neg (by norm_num : 0 ≤ (4:ℝ))]
  norm_num

theorem two_rejections_threshold : (4:ℝ)^(0.49:ℝ) < 2 := by
  calc
    (4:ℝ)^(0.49:ℝ) < (4:ℝ)^(1/2:ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    _ = 2 := by rw [← Real.sqrt_eq_rpow]; norm_num
end ORRW.Theorem11.Coupling
