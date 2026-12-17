import PolicyParentCover
import ControllerTriggers
import ObservedParentWindows

/-! Apply the child-policy estimate on a fixed invertible change of cell coordinates.
The marked single-site estimate is needed on the original table. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound
open ORRW.ControllerWindowPredicates ORRW.ChildRestriction ORRW.ParentWindowTiling

open private ORRW.Theorem11.Coupling.stateCoordinates ORRW.Theorem11.Coupling.vertexCoordinates
  ORRW.Theorem11.Coupling.runInNewCoordinates from PeriodicCovariance

variable {d : ℕ} {I L : Type*}

private theorem stateCoordinates_surjective (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det) :
    Function.Surjective (ORRW.Theorem11.Coupling.stateCoordinates (I := I) W) := by
  let e := matrixCellEquiv W inv
  let back := fun p : Cell d × I => (e.symm p.1,p.2)
  rintro ⟨x,i,H⟩
  refine ⟨(e.symm x,i,H.image (Sym2.map back)),?_⟩
  have right (p : Cell d × I) : ORRW.Theorem11.Coupling.vertexCoordinates W (back p)=p :=
    Prod.ext (e.apply_symm_apply p.1) rfl
  have rightEdge (z : Sym2 (Cell d × I)) :
      Sym2.map (ORRW.Theorem11.Coupling.vertexCoordinates W) (Sym2.map back z)=z := by
    rw [Sym2.map_map, show ORRW.Theorem11.Coupling.vertexCoordinates W ∘ back = id from funext right, Sym2.map_id]
    rfl
  change (e (e.symm x),i,(H.image (Sym2.map back)).image (Sym2.map (ORRW.Theorem11.Coupling.vertexCoordinates W))) = _
  have comp : Sym2.map (ORRW.Theorem11.Coupling.vertexCoordinates W) ∘ Sym2.map back = id := funext rightEdge
  simp [Finset.image_image,comp]

/-- The event of too many visits to some cell is identical on every proposal word.
The arbitrary finite initial marking is pulled back with the starting state. -/
theorem markedVisitEvent_changeCoordinates (T : Table (Cell d) I L)
    (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det) (z : St (Cell d) I) :
    ∃ z₀ : St (Cell d) I, ∀ N h : ℕ, ∀ t : ℝ, ∀ w : Fin N → Rows I L,
      (∃ u, t < cellVisits (markedProposalCell (changeCoordinates W T) z w) u h) ↔
      ∃ u, t < cellVisits (markedProposalCell T z₀ w) u h := by
  obtain ⟨s, rfl⟩ := stateCoordinates_surjective W inv z
  refine ⟨s,?_⟩
  intro N h t w
  let e := matrixCellEquiv W inv
  have pos (n : ℕ) : markedProposalCell (changeCoordinates W T) (ORRW.Theorem11.Coupling.stateCoordinates W s) w n =
      e (markedProposalCell T s w n) :=
    congrArg Prod.fst (ORRW.Theorem11.Coupling.runInNewCoordinates T W inv ((List.ofFn w).take n) s)
  have counts (u : Cell d) (k : ℕ) : cellVisits (markedProposalCell (changeCoordinates W T)
      (ORRW.Theorem11.Coupling.stateCoordinates W s) w) (e u) k = cellVisits (markedProposalCell T s w) u k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      by_cases hit : markedProposalCell T s w k = u <;> simp [cellVisits,ih,pos,e.injective.eq_iff,hit]
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨u,rfl⟩ := e.surjective v
    exact ⟨u,by rwa [counts] at hv⟩
  · rintro ⟨u,hu⟩
    exact ⟨e u,by rwa [counts]⟩

variable [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]

/-- A marked site estimate for the original table supplies the parent budget
on every invertible transform at the same scale and with the same constants. -/
theorem transformed_parent_budget (T : Table (Cell d) I L) (W : Matrix (Fin d) (Fin d) ℝ)
    (inv : IsUnit W.det) (ν : Measure (Rows I L)) [IsProbabilityMeasure ν]
    {Cv Pc R : ℝ} (hCv : 0≤Cv) (hPc : 0≤Pc) (hR : max 2 (Cv+2) ≤ R)
    (site : ∀ z : St (Cell d) I, (iid ν (hScale R+1)).real {w | ∃ u, (hScale R:ℝ)^(0.6:ℝ) <
      cellVisits (markedProposalCell T z w) u (hScale R+1)} ≤ (hScale R:ℝ)^(-(25*(Pc+9)))) :
    ParentBudget (changeCoordinates W T) ν Cv Pc R := by
  apply parent_budget _ _ hCv hPc hR
  intro z
  obtain ⟨s,ev⟩ := markedVisitEvent_changeCoordinates T W inv z
  convert site s using 2
  ext w
  exact ev _ _ _ w

/-- At large natural scales the buffer geometry is supplied by the fixed table.
Its cutoff precedes the row law, start, padded horizon, and test parameters. -/
theorem childEstimateAt_of_policyCover_eventually (T : Table (Cell d) I L) :
    ∀ᶠ R : ℕ in atTop, ∀ (ν : Measure (Rows I L)) [IsProbabilityMeasure ν]
      (i : I) (N : ℕ) (c : Cell d) (C : Conc (Cell d)) (Cv Pc : ℝ),
      ParentBudget T ν Cv Pc R → PolicyCover T ν i R N c C Cv Pc →
      ChildEstimateAt T i ν R N c C Pc := by
  have large := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (ORRW.ObservedRowController.ordinary_window_buffer T)
  filter_upwards [large] with R inside
  intro ν _ i N c C Cv Pc budget cover
  exact childEstimateAt_of_policyCover T ν i R N c C Cv Pc (Nat.cast_nonneg R) budget (inside c) cover

/-- For each fixed invertible normalization, the original marked-site estimate
and the observed-policy cover supply the controller's child estimate.
The large-scale cutoff is uniform over the reinforcement and over the policies. -/
theorem childData_changeCoordinates_of_cover [Nonempty L] (T : Table (Cell d) I L)
    (W : Matrix (Fin d) (Fin d) ℝ) (inv : IsUnit W.det)
    (Cv Pc : ℝ) (hCv : 0≤Cv) (hPc : 0≤Pc) :
    let S := changeCoordinates W T
    ∀ᶠ j : ℕ in atTop, ∀ (a : ℝ≥0∞) (ha : a≤1) (Kc : ℝ) (Cw : Cell d → Conc (Cell d)),
      (∀ u, (Cw u).S.u = u) → (∀ u, (Cw u).S.R = (j:ℝ)) →
      (∀ u, (Cw u).S.h = freshh j) → (∀ u, (Cw u).rho = 1/100) →
      (∀ u, (Cw u).K ≤ Kc) → (∀ u, (3/4:ℝ) ≤ (Cw u).S.p) →
      (∀ u, (Cw u).M = visitCap Cv j) →
      (∀ z : St (Cell d) I, (iid (tickLaw I L a ha) (hScale j+1)).real
        {w | ∃ u, (hScale j:ℝ)^(0.6:ℝ) <
            cellVisits (markedProposalCell T z w) u (hScale j+1)} ≤
              (hScale j:ℝ)^(-(25*(Pc+9)))) →
      (∀ n, 100*j^2 < n → ∀ (i : I) (x : Cell d) (M : ℕ), n+1 ≤ M →
        PolicyCover S (tickLaw I L a ha) i j (M+j^2) x (Cw x) Cv Pc) →
      ChildData S a ha Cv Pc Kc j := by
  intro S
  have num := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (max 2 (Cv+2))
  filter_upwards [childEstimateAt_of_policyCover_eventually S,num] with j useCover fit
  intro a ha Kc Cw hu hR hh hρ hK hp hM site cover
  have bud := transformed_parent_budget T W inv (tickLaw I L a ha) hCv hPc fit site
  exact ⟨Cw,hu,hR,hh,hρ,hK,hp,hM,fun n hn i x M hN =>
    useCover _ i _ x (Cw x) Cv Pc bud (cover n hn i x M hN)⟩

#print axioms markedVisitEvent_changeCoordinates
#print axioms childData_changeCoordinates_of_cover
#print axioms transformed_parent_budget
#print axioms childEstimateAt_of_policyCover_eventually
end ORRW.Theorem11.Coupling
