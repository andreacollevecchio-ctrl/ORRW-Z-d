import SelectedRecordWindows
import SelectedFlagCover

open Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum ORRW.ChildRestriction ORRW.ControllerWindowPredicates
open ORRW.Theorem11.Occupation ORRW.ParentWindowVisitBound ORRW.ParentWindowTiling ORRW.PolicyRecord
open ORRW.ParentWindowLocal
namespace OuterEntrance
variable {d : ℕ} {I L : Type*} {T : Table (Cell d) I L} {i : I} {R N : ℕ}
    {c : Cell d} {C : Conc (Cell d)} (P : CoverPolicy T i R N c C) (F : FineData d)
local notation "Word" => Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L
local notation "pathOf" => policyPath T i R N c C P

noncomputable def packingFactor (e : Cell d ≃L[ℝ] Cell d) :=
  (1+2*(1+‖e.symm.toContinuousLinearMap‖))^d

/-- Scalar and geometric conditions for promoting the fixed fine test family.
The cardinality cap Hmax applies to the finer list of holes. -/
structure PromotionFit (e : Cell d ≃L[ℝ] Cell d) (Hmax : ℕ) (J : ℝ) : Prop where
  hd : 2 ≤ d
  hR : 1 < (F.sc.R:ℝ)
  fine : F.sc.r = rScale d F.sc.R
  hrR : (F.sc.r:ℝ) ≤ F.sc.R
  hhr : hScale F.sc.r ≤ F.sc.r
  theta : 1.18 ≤ F.sc.t
  xi : F.sc.ξ < 0.1
  tracked : 1.01 ≤ F.sc.t-2*F.sc.ξ
  buffer : J*hScale F.sc.r ≤ (F.sc.R:ℝ)/100
  localFit : J*hScale F.sc.r + (F.sc.r:ℝ)/100 ≤ 4*F.sc.r
  holes : 1 ≤ F.sc.L
  clog : 0 ≤ F.sc.Clog
  size : 2*(1+J+F.sc.L) ≤ F.sc.r
  count : 4*((Hmax:ℝ)*packingFactor e)*(2*F.sc.L)^d ≤ (F.sc.r:ℝ)^d
  logSmall : Real.log F.sc.r ≤ 2*eta d*Real.log F.sc.R
  logLarge : 1 ≤ Real.log F.sc.R
  budget : 3*(1+F.sc.D^2/(1/100:ℝ)^2)*F.sc.Clog+3 < F.K

/-- Selection conditions on a single word. Each candidate's bad event is
evaluated at that candidate's own observed clock. -/
structure Selected (w : Word) : Prop where
  flags : ∀ y ∈ F.centres, y+c ∈ finalFlags P F w
  cover : ∀ x ∈ finalFlags P F w, ∃ u ∈ F.centres, dist (x-c) u ≤ (F.sc.r:ℝ)/10
  small : ¬ F.fineTrigger c (through P w (endpoint P w))
  band : ∀ k < endpoint P w, let recd := through P w k
    ¬ cpConc C recd ∧ ¬ F.bandFailure c recd (4*F.δ) (F.test F.coarse c).S.h ∧
    ¬ F.bandFailure c recd (5*F.sc.ξ) (F.test F.coarse c).S.h' ∧
    ((recd.filter (fun z => F.band c (4*F.δ) z.1)).length:ℝ) ≤
      F.bandConstant*(F.sc.R:ℝ)^2*Real.log F.sc.R
  good : w ∉ occBadSet F.sc F.centres pathOf (clock P F)

theorem selected_match (e : Cell d ≃L[ℝ] Cell d) (lat : TableInLattice T e)
    (Hmax : ℕ) (J : ℝ) (hJ : 0 ≤ J) (step : ∀ row z, dist (tick T row z).1 z.1 ≤ J)
    (fit : PromotionFit F e Hmax J) (radius : F.sc.R = R)
    (contains : ∀ x, (∃ v : Fin d → ℤ, e.symm x = latticePoint v) → x ∈ F.lattice)
    (test : C = F.test R c) (bound : F.centres.card ≤ Hmax)
    (w : Word) (sel : Selected P F w) :
    ∃ A : WindowInputs d, RecordMatchW (fun p => (policyAt P p).1) (List.ofFn w)
      (endpoint P w) R c C (packingFactor e) F.k₁ J A := by
  have dim := fit.hd
  letI : NeZero d := ⟨by omega⟩
  have r1 : (1:ℝ) ≤ F.sc.r := by
    rw [fit.fine]
    exact one_le_rScale (by omega) fit.hR.le
  have rp : (0:ℝ) < F.sc.r := by linarith
  have re := terminal_of_selected_flags P F w
    (fun x hx hf => sel.cover x ⟨hx,hf⟩) sel.small sel.band
  obtain ⟨S,small,flags,net⟩ := net_of_no_trigger P F w rp sel.small
  let Q := S.image (fun x => x-c)
  have size : Q.card ≤ F.k₁ := Finset.card_image_le.trans small.le
  obtain ⟨out,far⟩ := NormedSpace.exists_lt_norm ℝ (Cell d) (F.sc.t*F.sc.R)
  let X := completed P w out
  let Z := centredTrace P w
  have agree (j) (hj : j ≤ endpoint P w) : X j = pathOf w j := if_pos hj
  have realTrace : ∀ j y, y ∈ Z j → ∃ p : List (Rows I L), y = (policyAt P p).1.1-c := by
    intro j y hy
    obtain ⟨k,_,_,eq⟩ := trace_witness P w j y hy
    exact ⟨(List.ofFn w).take k,eq.symm⟩
  have packed := policy_trace_hole_packing T e lat i R N c C P F.centres Hmax bound Z realTrace
    (F.sc.L*F.sc.r) (mul_nonneg (by linarith [fit.holes]) rp.le)
  let A : WindowInputs d := by
    exact {
      R := F.sc.R
      r := F.sc.r
      hr := hScale F.sc.r
      T := endpoint P w+1
      ρ := 1/100
      K := F.K
      D := F.sc.D
      Clog := F.sc.Clog
      Cnt := Hmax*packingFactor e
      L := F.sc.L
      θ := F.sc.t
      ξ := F.sc.ξ
      J := J
      η := eta d
      p := relaxedFraction F.sc.r
      Y := X
      trace := Z
      htrace := by
        intro j y hy
        obtain ⟨k,kj,kd,eq⟩ := trace_witness P w j y hy
        exact ⟨k,kj,(agree k kd).trans eq⟩
      H := F.centres
      Flag := {y | y+c ∈ finalFlags P F w}
      S := Q
      hd := dim
      hR := fit.hR
      hr1 := by exact_mod_cast r1
      hrR := fit.hrR
      hhr := fit.hhr
      hρ0 := by norm_num
      hρ := le_rfl
      hθ := fit.theta
      hξ := fit.xi
      hJ0 := hJ
      hJhr := fit.buffer
      hL := fit.holes
      hClog := fit.clog
      hCnt := by unfold packingFactor; positivity
      hmax := by
        intro y hy
        obtain ⟨x,hx,near⟩ := net (y+c) hy
        exact ⟨x-c,Finset.mem_image_of_mem _ hx,by simpa only [dist_sub_right,add_sub_cancel_right]
          using (show dist ((y+c)-c) (x-c) < F.sc.r by rwa [dist_sub_right])⟩
      hH := sel.flags
      hcells := packed
      logEst := completed_log P F w out far re sel.good
      fineTest := by
        intro t start ends nf
        have endle := Nat.le_of_lt_succ ends
        have eq : X t = absoluteCell P w t - c := agree t (by omega)
        rw [eq] at start
        have tr : F.tracked c (absoluteCell P w t) :=
          ⟨absoluteCell_lattice P F e lat contains w t,
            start.trans (mul_le_mul_of_nonneg_right fit.tracked (Nat.cast_nonneg _))⟩
        have clean : ¬ F.flagged (through P w (endpoint P w)) (absoluteCell P w t) := by
          intro fl
          apply nf
          change X t+c ∈ finalFlags P F w
          rw [eq,sub_add_cancel]
          exact ⟨tr,fl⟩
        apply unflagged_count P F w out J hJ step (by rw [← radius]; exact fit.buffer)
          fit.localFit rp (hScale_pos rp) t _ endle clean
        exact start.trans (by rw [radius])
      hrL := fit.size
      hrC := fit.count
      hlogr := fit.logSmall
      hη := (eta_le (by omega : 1 ≤ d)).trans (by norm_num)
      hlogR := fit.logLarge
      hK := fit.budget }
  have key : F.sc.r = rScale d R := fit.fine.trans (by rw [radius])
  refine ⟨A, ?_, ?_, ?_, Nat.lt_succ_self _, agree, ?_, ?_, ?_, ?_, ?_, ?_, ?_, le_rfl⟩
  · exact congrArg Nat.cast radius
  · exact congrArg (fun m : ℕ => hScale m) fit.fine
  · exact congrArg (fun m : ℕ => relaxedFraction m) fit.fine
  · intro j hj y hy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨k,hkj,eq⟩ := cellsThrough_stoppedRec hj hu
    apply Finset.mem_image_of_mem
    simp only [cellsThrough,List.mem_toFinset,List.mem_map]
    refine ⟨_,List.mem_of_getElem? (i:=k) ?_,eq⟩
    rw [List.getElem?_take_of_lt (by omega : k < j+1)]
    exact through_get P w (hkj.trans hj.le)
  · rw [test]
    change (1/100:ℝ)*R ≤ (1/100:ℝ)*F.sc.R
    rw [radius]
  · rw [test]
    exact le_rfl
  · let B := (Finset.range (endpoint P w+1)).image X
    have actual : ∀ _j : ℕ, ∀ y ∈ B, ∃ p : List (Rows I L), y = (policyAt P p).1.1-c := by
      intro _ y hy
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hy
      exact ⟨_,agree k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))⟩
    have h := policy_trace_hole_packing T e lat i R N c C P Q F.k₁ size (fun _ => B) actual
      ((F.sc.r:ℝ)^d) (by positivity) 0
      (B.filter (fun y => ∃ x ∈ Q, dist y x < (F.sc.r:ℝ)^d)) (Finset.filter_subset _ _)
      (by
        intro y hy
        obtain ⟨x,hx,lt⟩ := (Finset.mem_filter.mp hy).2
        exact ⟨x,hx,lt.le⟩)
    change _ ≤ packingFactor e * F.k₁ * (((rScale d (F.sc.R:ℝ):ℝ)^d + 1)^d)
    rw [← fit.fine,mul_comm (packingFactor e)]
    exact h
  · intro u hu
    change u ∈ Q.image (fun x => x+c) at hu
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    rw [sub_add_cancel,test]
    exact (flags x hx).1.1
  · rw [test]
    exact size
  · rw [test]
    change (F.sc.r:ℝ)^d ≤ (rScale d (R:ℝ):ℝ)^d
    rw [key]

end OuterEntrance
end ORRW.Theorem11.Coupling
