import RecordedFreshCentreBound
import ObservedParentWindows

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum ORRW.ControllerWindowPredicates ORRW.ChildRestriction
variable {d : ℕ} {I L : Type*}
local notation "Row" => Rows I L
local notation "State" => St (Cell d) I

/-- One record entry per interior tick, including holds. -/
noncomputable def childTrace (D : Set (Cell d)) (xs : List State) :=
  xs.filter (fun z => decide (z.1 ∈ D))

private theorem index_split {A : Type*} (p q : List A) (k : ℕ) :
    (p++q)[p.length+k]? = q[k]? := by simp [List.getElem?_append_right]

private theorem cells_split (p q : List State) (k : ℕ) :
    cellsThrough (p++q) (p.length+k) =
      (p.map Prod.fst).toFinset ∪ ((q.take (k+1)).map Prod.fst).toFinset := by
  simp [cellsThrough, Nat.add_assoc,List.take_append]
  ext y; simp

/-- Filtering the earlier history preserves the relaxed test at the shifted index:
all earlier cells which could contribute belong to the child. -/
private theorem relaxed_child_iff (C : Conc (Cell d)) (D : Set (Cell d))
    (p q : List State) (k : ℕ) (near : ∀ z ∈ q, Metric.ball z.1 (C.rho*C.S.R) ⊆ D) :
    Relaxed C (childTrace D p ++ q) ((childTrace D p).length+k) ↔
      Relaxed C (p++q) (p.length+k) := by
  simp only [Relaxed,index_split,cells_split]
  apply exists_congr
  intro z
  apply and_congr_right
  intro eq
  have inside := near z (List.mem_of_getElem? eq)
  suffices eqs : ((List.map Prod.fst (childTrace D p)).toFinset ∪ ((q.take (k+1)).map Prod.fst).toFinset).filter (fun y => y∈Metric.ball z.1 (C.rho*C.S.R)) = ((List.map Prod.fst p).toFinset ∪ ((q.take (k+1)).map Prod.fst).toFinset).filter (fun y => y∈Metric.ball z.1 (C.rho*C.S.R)) by rw [eqs]
  ext y
  simp only [Finset.mem_filter,Finset.mem_union,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨mem,hy⟩
    refine ⟨?_,hy⟩
    rcases mem with ⟨v,hv,ey⟩ | right
    · exact Or.inl ⟨v,(List.mem_filter.mp hv).1,ey⟩
    · exact Or.inr right
  · rintro ⟨mem,hy⟩
    refine ⟨?_,hy⟩
    rcases mem with ⟨v,hv,ey⟩ | right
    · exact Or.inl ⟨v,List.mem_filter.mpr ⟨hv,decide_eq_true (ey.symm ▸ inside hy)⟩,ey⟩
    · exact Or.inr right

/-- A completed ordinary failure transfers to the restricted record at the number of
interior ticks preceding its start. Both tests count each tick of the window. -/
theorem beforeCapFail_child_of_window (C : Conc (Cell d)) (D : Set (Cell d))
    (p q r : List State) (len : q.length=C.S.h) (win : ∀ z∈q,z.1∈D)
    (near : ∀ z∈q,Metric.ball z.1 (C.rho*C.S.R) ⊆ D)
    (start : StartIn C (p++q) p.length)
    (fails : FailsAt C (p++q) C.S.p p.length C.S.h)
    (cap : (p++q++r).length < C.M) :
    BeforeCapFail (flConc C) (cpConc C) (childTrace D (p++q++r)) := by
  let p' := childTrace D p
  have eq : childTrace D (p++q++r) = (p'++q)++childTrace D r := by
    simp only [childTrace,List.filter_append,p']
    rw [List.filter_eq_self.mpr (fun z hz => decide_eq_true (win z hz))]
  have st : StartIn C (p'++q) p'.length := by
    simpa [StartIn,List.getElem?_append_right] using start
  have fl : FailsAt C (p'++q) C.S.p p'.length C.S.h := by
    unfold FailsAt at fails ⊢
    simp only [Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel_left] at fails ⊢
    convert fails using 1
    apply Finset.sum_congr rfl
    intro k _
    rw [show Relaxed C (p'++q) (p'.length+k) ↔ _ from relaxed_child_iff C D p q k near]
  rw [eq]
  refine ⟨(p'++q).length,by simp,?_,?_⟩
  · rw [List.take_left]
    exact Or.inl ⟨p'.length,by simp [len],st,fl⟩
  · intro k hk spent
    change C.M ≤ _ at spent
    have bound := spent.trans (List.length_filter_le _ _)
    have hp : p'.length ≤ p.length := List.length_filter_le _ _
    have cut : (((p'++q)++childTrace D r).take k).length ≤ k := List.length_take_le _ _
    simp only [List.length_append] at *
    omega

/-- The restricted chronological record, evaluated on one finite iid word. -/
noncomputable def restrictedFreshRecord (T : Table (Cell d) I L) (i : I) (m : ℕ)
    (v : Fin m → Row) (c : Cell d) := childTrace (Metric.closedBall c (4*(freshB m:ℝ))) (freshRecord T i m v)

private theorem run_window (T : Table (Cell d) I L) (i : I) (v : List Row) (s k : ℕ) :
    run T (0,i,∅) (v.take (s+k)) = run T (run T (0,i,∅) (v.take s)) ((v.drop s).take k) := by
  rw [List.take_add,ORRW.InnerHitContinuation.run_append]

/-- Centre the child at the window's own initial cell. For h=o(b), the whole window
and every local potential neighbourhood fit in the child. -/
theorem fresh_bad_in_child {T : Table (Cell d) I L} (i : I) (K : ℝ) (m : ℕ)
    (J : ℝ) (J0 : 0≤J) (step : ∀ r z, ‖(tick T r z).1-z.1‖≤J)
    (buffer : (freshh (freshB m):ℝ)*J ≤ freshB m)
    (Cf : Cell d → Conc (Cell d)) (hu : ∀ c,(Cf c).S.u=c)
    (hR : ∀ c,(Cf c).S.R=(freshB m:ℝ)) (hh : ∀ c,(Cf c).S.h=freshh (freshB m))
    (hρ : ∀ c,(Cf c).rho=1/100) (hK : ∀ c,(Cf c).K+1≤K) (hp : ∀ c,(3/4:ℝ)≤(Cf c).S.p)
    (hcap : ∀ c,m+1<(Cf c).M) (hb : 1≤freshB m)
    (shift : ((m:ℝ)+1)/((1/100:ℝ)*(freshB m:ℝ))^2 ≤ Real.log (freshB m))
    (u : Cell d) (v : Fin m → Row) (bad : v∈freshCentreBad T i K m u) :
    ∃ s≤m, let c := pos T i (List.ofFn v) s
      BeforeCapFail (flConc (Cf c)) (cpConc (Cf c)) (restrictedFreshRecord T i m v c) := by
  simp only [freshCentreBad,Set.mem_setOf_eq,OrdinaryTest] at bad
  push_neg at bad
  obtain ⟨s,_,endw,low⟩ := bad
  let h := freshh (freshB m)
  have hpos : 0<h := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0<freshB m)) _)
  have sm : s≤m := by change s+h≤m+1 at endw; omega
  let xs := freshRecord T i m v
  let c := pos T i (List.ofFn v) s
  let C := Cf c
  let D := Metric.closedBall c (4*(freshB m:ℝ))
  let p := xs.take s
  let q := (xs.drop s).take h
  let r := (xs.drop s).drop h
  have xl : xs.length=m+1 := freshRecord_length _ _ _ _
  have pl : p.length=s := by simp [p,xl,show s≤m+1 by omega]
  have ql : q.length=h := by simp [q,xl]; omega
  have cut : p++q=xs.take (s+h) := List.take_add.symm
  have split : p++q++r=xs := by simp [p,q,r,List.append_assoc]
  have hrpos : (0:ℝ)<freshB m := by exact_mod_cast (by omega : 0<freshB m)
  have close (z) (hz : z∈q) : dist z.1 c ≤ freshB m := by
    obtain ⟨k,hk,hz⟩ := List.mem_iff_getElem.mp hz
    have km : s+k≤m := by rw [ql] at hk; change s+h≤m+1 at endw; omega
    have state : z = run T (0,i,∅) ((List.ofFn v).take (s+k)) := by
      have get : xs[s+k]? = some z := by
        have e : q[k]? = some z := (List.getElem?_eq_getElem hk).trans (congrArg some hz)
        simpa only [q,List.getElem?_take_of_lt (by omega : k<h),List.getElem?_drop] using e
      exact (Option.some.inj (get.symm.trans (freshRecord_getElem? T i m v km)))
    rw [state,run_window]
    have travel := ORRW.ChildRestriction.run_dist T J (fun r z => by simpa [dist_eq_norm] using step r z)
      (((List.ofFn v).drop s).take k) (run T (0,i,∅) ((List.ofFn v).take s))
    have short : (((List.ofFn v).drop s).take k).length ≤ h :=
      (List.length_take_le _ _).trans (by omega)
    exact travel.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast short) J0).trans buffer)
  have cap : xs.length < C.M := xl ▸ hcap c
  refine ⟨s,sm,?_⟩
  change BeforeCapFail _ _ (childTrace D xs)
  rw [← split]
  apply beforeCapFail_child_of_window C D p q r (ql.trans (hh c).symm)
  · intro z hz
    change dist z.1 c ≤ _
    linarith [close z hz]
  · intro z hz y hy
    change dist y z.1 < C.rho*C.S.R at hy
    rw [hρ c,hR c] at hy
    change dist y c ≤ _
    linarith [dist_triangle y z.1 c,close z hz]
  · rw [cut,pl]
    apply (startIn_take C _ (by omega : s<s+h)).2
    refine ⟨_,freshRecord_getElem? T i m v sm,?_⟩
    change dist c C.S.u < C.S.R
    change dist c (Cf c).S.u < (Cf c).S.R
    rw [hu,hR,dist_self]
    exact hrpos
  · rw [cut,pl]
    apply (failsAt_take C _ C.S.p (by rw [hh c] : s+C.S.h≤s+h)).2
    exact fresh_window_failsAt i K m v C (hR c) (hh c) (hρ c) (hK c) (hp c) hb shift endw low
  · rwa [split]

#print axioms beforeCapFail_child_of_window
#print axioms fresh_bad_in_child
end ORRW.Theorem11.Coupling
