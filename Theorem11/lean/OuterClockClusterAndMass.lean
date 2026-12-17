import PolicyOuterWindowSupply
import RetryPotentialSplit
import ClusterWindow
import PolicyAttemptFromPotential

open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum ORRW.ChildRestriction ORRW.ControllerWindowPredicates
open ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling ORRW.PolicyRecord
namespace OuterEntrance
variable {d : ℕ} {I L : Type*} {T : Table (Cell d) I L} {i : I} {R N : ℕ}
    {c : Cell d} {C : Conc (Cell d)} (P : CoverPolicy T i R N c C) (F : FineData d)
local notation "Word" => Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L
local notation "Y" => policyPath T i R N c C P

/-- An observed dense cluster across a fast annulus window forces the actual clock to
expire no later than its last tick. Other interruption causes may have occurred first. -/
theorem fast_cluster_stops_clock (w : Word) (a n : ℕ)
    (ends : a + (F.test F.coarse c).S.h' = n+1)
    (hh : 0 < (F.test F.coarse c).S.h') (hp : 0 < (F.test F.coarse c).S.p)
    (band : F.band c (5*F.sc.ξ) (absoluteCell P w a))
    (Q : Finset (Cell d)) (x : Cell d) (b H : ℝ) (hb : 0 ≤ b) (hH : 0 ≤ H)
    (fits : b+H < (F.test F.coarse c).rho*(F.test F.coarse c).S.R)
    (heavy : (F.test F.coarse c).K * Real.log (F.test F.coarse c).S.R <
      (Q.card : ℝ) * ((1+(b+H))^2)⁻¹)
    (past : Q ⊆ cellsThrough (through P w n) a) (near : ∀ y ∈ Q, dist y x ≤ b)
    (stay : ∀ j, a ≤ j → j < n+1 → dist x (absoluteCell P w j) ≤ H) :
    clock P F w ≤ n := by
  have fail := failsAt_of_persistent_cluster (F.test F.coarse c) (through P w n)
    _ a _ Q x b H hp hh hb hH fits heavy past near (fun j lo hi =>
      ⟨_,through_get P w (by omega),stay j lo (by omega)⟩)
  have test : F.bandFailure c (through P w n) (5*F.sc.ξ) (F.test F.coarse c).S.h' :=
    ⟨a,by rw [through_length,ends],_,through_get P w (by omega),band,fail⟩
  exact (clock_le_iff P F w n).2 (.inr (.inl ⟨n,le_rfl,.inr (.inr (.inl test))⟩))

/-- Count distinct centred cells in the outer shell by the actual band visit counter. -/
theorem shell_card_live (w : Word) (n : ℕ) (liveTick : n < clock P F w)
    (A : Finset (Cell d)) (seen : ∀ u ∈ A, ∃ j ≤ n, Y w j = u)
    (outer : ∀ u ∈ A, ‖u‖ ≤ (F.sc.t+4*F.δ)*F.sc.R)
    (shell : ∀ u ∈ A, F.sc.t*F.sc.R < ‖u‖) :
    (A.card : ℝ) ≤ F.bandConstant*(F.sc.R:ℝ)^2*Real.log F.sc.R := by
  let recd := (through P w n).filter (fun z => F.band c (4*F.δ) z.1)
  have incl : A ⊆ (recd.map (fun z => z.1-c)).toFinset := by
    intro u hu
    obtain ⟨j,hj,rfl⟩ := seen u hu
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    refine ⟨_, List.mem_filter.mpr ⟨List.mem_of_getElem? (through_get P w hj), ?_⟩,rfl⟩
    apply decide_eq_true
    change |‖Y w j‖ - F.sc.t*F.sc.R| ≤ 4*F.δ*F.sc.R
    rw [abs_of_pos (sub_pos.mpr (shell _ hu))]
    linarith [outer _ hu]
  have card : A.card ≤ recd.length := (Finset.card_le_card incl).trans
    (by simpa using (List.toFinset_card_le (recd.map (fun z => z.1-c))))
  have budget : (recd.length : ℝ) ≤ F.bandConstant*(F.sc.R:ℝ)^2*Real.log F.sc.R :=
    le_of_not_gt (fun h => (live P F liveTick).2.1 (.inr (.inr (.inr (.inl h)))))
  exact (show (A.card : ℝ) ≤ recd.length by exact_mod_cast card).trans budget

/-- The live occupation count and band visit counter pay for all distinct recorded
cells of a comparison domain, except the specified large-hole contribution. -/
theorem domain_card_live (w : Word) (n : ℕ) (liveTick : n < clock P F w)
    (A : Finset (Cell d)) (seen : ∀ u ∈ A, ∃ j ≤ n, Y w j = u)
    (outer : ∀ u ∈ A, ‖u‖ ≤ (F.sc.t+4*F.δ)*F.sc.R) (Mhole : ℝ)
    (holes : ((A.filter (fun u => u ∉ outsideHoles F.centres (F.sc.L*F.sc.r))).card : ℝ) ≤ Mhole) :
    (A.card : ℝ) ≤ F.sc.Clog*(F.sc.R:ℝ)^2*Real.log F.sc.R + Mhole +
      F.bandConstant*(F.sc.R:ℝ)^2*Real.log F.sc.R := by
  apply distinct_mass_le_of_live F.sc F.centres (Y w) n (live P F liveTick).1 A seen _ _ holes
  exact shell_card_live P F w n liveTick _ (fun u hu => seen u (Finset.mem_filter.mp hu).1)
    (fun u hu => outer u (Finset.mem_filter.mp hu).1) (fun _ hu => (Finset.mem_filter.mp hu).2.2)

/-- At an admissible fine pole, shell cells are paid for by the actual band counter.
Only the local potential and the number of far cells in the large holes are inputs. -/
theorem fine_potential_live (w : Word) (n : ℕ) (liveTick : n < clock P F w)
    (A : Finset (Cell d)) (seen : ∀ u ∈ A, ∃ j ≤ n, Y w j = u)
    (outer : ∀ u ∈ A, ‖u‖ ≤ (F.sc.t+4*F.δ)*F.sc.R)
    (y : Cell d) (pole : ‖y‖ ≤ (F.sc.t - F.sc.ξ / 2)*F.sc.R)
    {b gap : ℝ} (hb : 0 < b) (hg : 0 < gap) (fits : ‖y‖ + gap ≤ F.sc.t*F.sc.R)
    (hc : 0 < F.sc.D*(F.sc.r:ℝ)) (Kloc Mhole : ℝ)
    (localBound : potentialAt (A.filter (fun u => ‖u-y‖ < b)) y ≤ Kloc)
    (holeBound : ((A.filter (fun u => b ≤ ‖u-y‖ ∧
      u ∉ outsideHoles F.centres (F.sc.L*F.sc.r))).card : ℝ) ≤ Mhole) :
    potentialAt A y ≤ Kloc + Mhole / b^2 +
      (1+(F.sc.D*(F.sc.r:ℝ))^2/b^2)*(F.sc.Clog*Real.log F.sc.R) +
      (F.bandConstant*(F.sc.R:ℝ)^2*Real.log F.sc.R)/gap^2 := by
  apply restricted_potential_at_r_tick F.sc F.centres (Y w) n (live P F liveTick).1
    hc y pole hb hg fits A seen _ _ _ localBound holeBound
  exact shell_card_live P F w n liveTick _ (fun u hu => seen u (Finset.mem_filter.mp hu).1)
    (fun u hu => outer u (Finset.mem_filter.mp hu).1) (fun _ hu => (Finset.mem_filter.mp hu).2.2.2)

/-- At a coarse tick the mass bound works at every pole in the shell. -/
theorem coarse_potential_live (w : Word) (n : ℕ) (liveTick : n < clock P F w)
    (A : Finset (Cell d)) (seen : ∀ u ∈ A, ∃ j ≤ n, Y w j = u)
    (outer : ∀ u ∈ A, ‖u‖ ≤ (F.sc.t+4*F.δ)*F.sc.R)
    (y : Cell d) {b : ℝ} (hb : 0 < b) (Kloc Mhole : ℝ)
    (localBound : potentialAt (A.filter (fun u => ‖u-y‖ ≤ b)) y ≤ Kloc)
    (holeBound : ((A.filter (fun u => u ∉ outsideHoles F.centres (F.sc.L*F.sc.r))).card : ℝ) ≤ Mhole) :
    potentialAt A y ≤ Kloc + (F.sc.Clog*(F.sc.R:ℝ)^2*Real.log F.sc.R + Mhole +
      F.bandConstant*(F.sc.R:ℝ)^2*Real.log F.sc.R)/b^2 :=
  restricted_potential_at_s_tick A y hb _ _ localBound
    (domain_card_live P F w n liveTick A seen outer Mhole holeBound)

end OuterEntrance
end ORRW.Theorem11.Coupling
