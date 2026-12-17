import TangentShadow
import EscapeSupport
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling.OuterEntrance
open PathMaximum ORRW.ControllerTriggers ORRW.Theorem11.Occupation
open ORRW.InnerHitContinuation
namespace Tangent

variable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {U : Finset (Cell d)}
  {h : ℕ} {slots : Fin h → Option U} {F : Finset U}
  {c y : Cell d} {R t : ℕ} {ell err reward : ℝ}
  {region : Set (Cell d)} {β : OccupationBrownian d Ξ}

theorem slot_clearance (listed : ∀ k j, slots k = some j → j ∈ F)
    {p q : Cell d} (close : dist q (p-c) ≤ err) (he : err ≤ ell) (hp : 0 < ell)
    (clear : ∀ u ∈ F, 8 * ell < dist p u.val) :
    avoidsAt (Finset.image (fun z => z-c) (slotSet U slots) : Finset (Cell d)) (5*ell) q := by
  intro z hz
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨k,rfl⟩ := Family.decode_slot hu
  have hm : readSlot slots k ∈ F := listed k.val _ (Option.some_get k.property).symm
  have tri := dist_triangle (p-c) q ((readSlot slots k).val-c)
  rw [dist_sub_right,dist_comm (p-c) q] at tri
  linarith [clear _ hm]

/-- The endpoint is excluded from the trial payment. The final floor(R²/25)
integer times before the endpoint are available without a continuity estimate. -/
theorem shadow_of_coarse_event (listed : ∀ k j, slots k = some j → j ∈ F)
    (hp : 0 < ell) (he : err ≤ ell) (mar : 1.85*R+err ≤ 1.9*R)
    (interior : 0.8*R+err < R) (price : reward ≤ (R:ℝ)^2/25-1)
    (inside : ∀ q, ‖q‖ ≤ 1.9*R → avoidsAt
      (Finset.image (fun z => z-c) (slotSet U slots) : Finset (Cell d)) (5*ell) q → q ∈ region)
    (time : (R:ℝ)^2/25 ≤ t) {w : Ξ} (evt : coarseEscapeEvent β c R F ell t y w) :
    Shadow region (Finset.image (fun z => z-c) (slotSet U slots) : Finset (Cell d))
      ell R err reward (fun j => y-c + β.path j w) t := by
  constructor
  · intro k hk q close
    rw [sub_add_eq_add_sub] at close
    have seg := evt.1 k hk.le
    have av := slot_clearance listed close he hp seg.2
    exact ⟨inside q (walk_norm_le close (by linarith [seg.1])) av,av⟩
  · let n := ⌊(R:ℝ)^2/25⌋₊
    have nf : (n:ℝ) ≤ (R:ℝ)^2/25 := Nat.floor_le (by positivity)
    have nt : n ≤ t := Nat.cast_le.mp (nf.trans time)
    have pay : reward ≤ (n:ℝ) := by
      have hn : (R:ℝ)^2/25 < (n:ℝ)+1 := Nat.lt_floor_add_one _
      linarith
    refine pay.trans (Nat.cast_le.mpr ?_)
    have card : (Finset.Ico (t-n) t).card = n := by rw [Nat.card_Ico]; omega
    refine card.ge.trans (Finset.card_le_card ?_)
    intro k hk
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hk
    have tk : (t:ℝ) ≤ (k:ℝ) + n := by exact_mod_cast (show t ≤ k+n by omega)
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,?_⟩
    rw [sub_add_eq_add_sub]
    linarith [evt.2 k hi.le (by linarith)]
end Tangent
end ORRW.Theorem11.Coupling.OuterEntrance
