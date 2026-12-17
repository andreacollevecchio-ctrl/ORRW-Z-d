import BlockOccupationExport
import CatalogueWeightBudget
open Set MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.Theorem11.Occupation ORRW.ParentWindowTiling
namespace OuterEntrance
variable {d : ℕ} {Ω H Ξ : Type*} {I L : Type*}

section
variable (S : BlockSetup d) (Y : Ω → ℕ → Cell d) (T : Ω → ℕ) (p : Cell d)
  (ha : 0 ≤ S.a) (hab : 1 ≤ S.a * (S.D * S.r)^2) (hx : 0 ≤ S.ξ)
include ha hab hx

/-- The next real start after a reset is a genuine return. A prior entry
exists even if the current block starts in the outer part of the excursion. -/
theorem blkReset_return {w : Ω} {j : ℕ}
    (live : blkStart S Y T p (j+1) w < T w) (reset : blkReset S Y T p w j) :
    returnsAt S.entry S.rho Y T w (blkStart S Y T p (j+1) w) := by
  have inside : ∀ x ∈ S.entry, ‖x‖ ≤ S.rho :=
    fun _ h => (excEntry_norm S.centres S.r S.R h).trans (S.tR_le_rho hx)
  have before := (blkStart_le_succ S Y T p ha hab j w).trans_lt live
  have first := blkStart_mono S Y T p ha hab w (Nat.zero_le j)
  have mem := ((firstFrom_spec (entry_ex S Y T w 0)).2.resolve_right
    (not_le.mpr (first.trans_lt before))).2
  rw [returnsAt_iff_gap _ _ _ _ inside]
  rw [blkStart_succ_of_lt S Y T p before,
    blkNext_of_not S Y T p reset] at live ⊢
  let u := exitAfter S Y T w (blkStart S Y T p j w)
  obtain ⟨us,hit⟩ := firstFrom_spec (entry_ex S Y T w u)
  have ins := (hit.resolve_right (not_le.mpr live)).2
  have out : S.rho < ‖Y w u‖ :=
    (exitAfter_exit S Y T w _).resolve_left (not_le.mpr (us.trans_lt live))
  have ult := lt_of_le_of_ne us (by
    intro eq
    exact (not_le.mpr out) (eq.symm ▸ inside _ ins))
  refine ⟨live,ins,blkStart S Y T p 0 w,u,first.trans_lt (exitAfter_gt S Y T w _),
    ult,mem,out,?_⟩
  intro k uk ks hk
  exact firstFrom_not ks uk (Or.inl ⟨ks.trans live,hk⟩)

theorem blkReset_count (w : Ω) {n : ℕ} (hn : n < blkCount S Y T p w) :
    ((Finset.range n).filter (blkReset S Y T p w)).card ≤ excCount S.entry S.rho Y T w - 1 := by
  refine le_trans (Finset.card_le_card ?_)
    (returns_card S.entry S.rho Y T w (fun j => blkStart S Y T p j w) n ?_)
  · intro j hj
    obtain ⟨mem,reset⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨mem,blkReset_return S Y T p ha hab hx
      (lt_blkCount S Y T p (lt_of_le_of_lt (Finset.mem_range.mp mem) hn)) reset⟩
  · intro j hj
    exact blkStart_lt_succ S Y T p ha hab (lt_blkCount S Y T p (hj.trans hn))

theorem blkScore_ordinary {w : Ω} {j : ℕ} (live : blkStart S Y T p (j+1) w < T w)
    (ordinary : ¬ returnsAt S.entry S.rho Y T w (blkStart S Y T p (j+1) w)) :
    blkScore S Y T p j w ≤
      Real.log (smoothRadius (S.D*S.r) p (Y w (blkStart S Y T p (j+1) w))) -
      Real.log (smoothRadius (S.D*S.r) p (Y w (blkStart S Y T p j w))) := by
  have before := (blkStart_le_succ S Y T p ha hab j w).trans_lt live
  let t := blkStart S Y T p j w
  have h : (blkCfg S Y T p w t).nextT t < (blkCfg S Y T p w t).e := by
    by_contra no
    exact ordinary (blkReset_return S Y T p ha hab hx live no)
  unfold smoothRadius blkScore
  rw [if_pos before, blkStart_succ_of_lt S Y T p before, blkNext_of_lt S Y T p h,
    phi_eq, phi_eq]
  unfold blockScore
  rw [if_pos h, blkCfg_Y_of_le S Y T p w (blkCfg_lt_next S Y T p ha hab w t).le,
    blkCfg_Y_of_le S Y T p w (le_refl t)]
  exact le_rfl
end
end OuterEntrance
end ORRW.Theorem11.Coupling
