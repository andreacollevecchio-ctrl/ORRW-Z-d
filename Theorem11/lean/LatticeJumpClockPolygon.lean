import JumpEndpointCovariance
import ORRWJumpClockTransfer

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Classical Topology
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.JumpClockTimeChange ORRW.ClippedJumpClock ORRW.Theorem11.ProposalArrays ORRW.Theorem11.JumpClock
variable {d : ℕ}
local notation "T" => latticeTable d

def latticeEmbedding : Zd d →+ (Fin d → ℝ) where
  toFun x := fun j => (x j : ℝ)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

def streamRow (t : ℕ) (ω : Stream d) := ω t

theorem countAt_eq_jcAt (ω : Stream d) (t : ℕ) :
    countAt T () streamRow t ω = (jcAt T (start0 d) ω t : ℝ) := by
  simp only [jcAt,prefixRows_eq]; rfl

theorem inverse_eq_cut (ω : Stream d) (k : ℕ) :
    invClock (fun t => countAt T () streamRow t ω) k = genTime T (start0 d) ω k := by
  simp only [invClock,genTime,countAt_eq_jcAt,Nat.cast_le]

/-- Pathwise equality, including the inverse clock's default on finite-jump streams. -/
theorem clock_position_eq_W (ω : Stream d) (k : ℕ) :
    tickPos T () streamRow latticeEmbedding (fun _ => 0) ω
      (invClock (fun t => countAt T () streamRow t ω) k) = W d k ω := by
  rw [inverse_eq_cut]
  unfold W Wpos genState
  split_ifs with h
  · simp only [tickPos,position,vertex,tickState,prefixRows_eq,add_zero]
    rfl
  · have empty : {t | k≤jcAt T (start0 d) ω t}=∅ := Set.not_nonempty_iff_eq_empty.mp h
    have zero : genTime T (start0 d) ω k = 0 := by rw [genTime,empty]; simp
    rw [zero]
    simp [tickPos,position,vertex,tickState,start0,run,latticeEmbedding]

local instance : MeasurableSpace (JumpPath d) := borel _
local instance : BorelSpace (JumpPath d) := ⟨rfl⟩

/-- The genuine-jump law in the variance theorem is exactly the output law
of the periodic clock-transfer theorem at compact horizon one. -/
theorem jumpPolygonLaw_clock [NeZero d] (a : ℝ≥0∞) (ha : a≤1) (n : ℕ) :
    lawOf (law d a ha) (measurable_jumpPolygon
      (measurable_tickPos T () streamRow latticeEmbedding (fun _ => 0) (fun t => measurable_pi_apply t))
      (countAt_measurable T () streamRow (fun t => measurable_pi_apply t)) 1 n) = jumpPolygonLaw a ha n := by
  apply Subtype.ext
  change (law d a ha).map _ = (law d a ha).map _
  apply congrArg (fun f : Stream d → JumpPath d => (law d a ha).map f)
  funext ω
  change polygon 1 (ORRW.ClippedJumpClock.scale n) n _ = polygon 1 (ORRW.ClippedJumpClock.scale n) n _
  apply congrArg (polygon 1 (ORRW.ClippedJumpClock.scale n) n)
  funext k
  exact clock_position_eq_W ω k

#print axioms clock_position_eq_W
#print axioms jumpPolygonLaw_clock
end ORRW.FreshLatticeSymmetry.NN
