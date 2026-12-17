import PeriodicCompactPathLimits
import NearestCompactClockAssembly

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal Topology Matrix
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11.ProposalArrays ORRW.Theorem11.PathMaximum ORRW.Theorem11.Coupling
open ORRW.ClippedJumpClock ORRW.JumpClockTimeChange ORRW.Theorem11.JumpClock
open private label_uniform label_run labelRow from PeriodicNearestGreenTransfer
open private embedState embedMarks embedded_run from EmbeddedNearestProposal
variable {d : ℕ} {K L : Type*}
local instance (H : ℝ) : MeasurableSpace C(Interval H, Fin d → ℝ) := borel _
local instance (H : ℝ) : BorelSpace C(Interval H, Fin d → ℝ) := ⟨rfl⟩

theorem proposalPolygonLaw_label_equiv [Fintype L] [Nonempty L] [Fintype K] [Nonempty K]
    [MeasurableSpace L] [MeasurableSingletonClass L] [MeasurableSpace K] [MeasurableSingletonClass K]
    (S : Table (Cell d) Unit K) (T : Table (Cell d) Unit L) (f : L ≃ K)
    (same : ∀ l, S () (f l)=T () l) (a : ℝ≥0∞) (ha : a≤1) (H : ℝ) (n : ℕ) :
    proposalPolygonLaw S () (tickLaw Unit K a ha) H n = proposalPolygonLaw T () (tickLaw Unit L a ha) H n := by
  apply Subtype.ext
  refine (wordPolygon_law S () (tickLaw Unit K a ha) H n).symm.trans (Eq.trans ?_ (wordPolygon_law T () (tickLaw Unit L a ha) H n))
  let m := ⌈(n:ℝ)*H⌉₊
  let rename := fun (w : Fin m → Rows Unit L) (j : Fin m) => labelRow f (w j)
  have row : MeasurePreserving (labelRow f) (tickLaw Unit L a ha) (tickLaw Unit K a ha) :=
    measurePreserving_pi _ _ fun _ => (label_uniform f).prod (MeasurePreserving.id (PMF.bernoulli a ha).toMeasure)
  have word : MeasurePreserving rename (words (tickLaw Unit L a ha) m) (words (tickLaw Unit K a ha) m) :=
    measurePreserving_pi _ _ fun _ => row
  rw [← word.map_eq,Measure.map_map (measurable_of_finite _) word.measurable]
  congr 1
  funext w
  apply congrArg (polygon H (ORRW.ClippedJumpClock.scale n) n)
  funext k
  apply congrArg (cellCoordinates d)
  unfold pos
  have eq : List.ofFn (rename w)=(List.ofFn w).map (labelRow f) := by simp [rename,List.map_ofFn,Function.comp_def]
  rw [eq,← List.map_take,label_run S T f same]

theorem embedded_proposal_polygon_law [NeZero d] (a : ℝ≥0∞) (ha : a≤1) (H : ℝ) (n : ℕ) :
    proposalPolygonLaw (embeddedDirections (cellEmbedding d)) () (tickLaw Unit (Dir d) a ha) H n =
      signedProposalPolygonLaw a ha H n := by
  apply Subtype.ext
  apply congrArg (fun f => (law d a ha).map f)
  funext w
  apply congrArg (polygon H (ORRW.ClippedJumpClock.scale n) n)
  funext k
  let e := cellEmbedding d
  have start : embedState e (0,(),∅) = (0,(),∅) := by simp [embedState,embedMarks]
  unfold tickPos tickState
  rw [← start,embedded_run e (cellEmbedding_injective d)]
  rfl

end ORRW.FreshLatticeSymmetry.NN
