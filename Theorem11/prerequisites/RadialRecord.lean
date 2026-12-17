import RadialHitting

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
namespace ORRW.Theorem11.Coupling

open ProposalArrays PathMaximum

/-- The first successful test strictly before a deadline, or the deadline
itself when there is none. -/
noncomputable def firstRecordTick (P : ℕ → Prop) (deadline : ℕ) : ℕ := by
  classical
  exact if h : ∃ t, t<deadline ∧ P t then Nat.find h else deadline

theorem firstRecordTick_spec (P : ℕ → Prop) (d : ℕ) :
    let t := firstRecordTick P d
    t≤d ∧ (∀ u<t, ¬P u) ∧ (t<d → P t) := by
  classical
  unfold firstRecordTick
  split
  · rename_i h
    have hs := Nat.find_spec h
    exact ⟨hs.1.le, fun u hu hp => Nat.find_min h hu ⟨hu.trans hs.1,hp⟩, fun _ => hs.2⟩
  · rename_i h
    exact ⟨le_rfl, fun u hu hp => h ⟨u,hu,hp⟩, fun hu => (Nat.lt_irrefl _ hu).elim⟩

theorem firstRecordTick_stop {A : Type*} {M : ℕ} (P : (Fin M → A) → ℕ → Prop)
    (kill : (Fin M → A) → ℕ) (stop : ProposalStoppingRule kill)
    (known : ∀ t w v, (∀ j : Fin M, j.val<t → w j=v j) → (P w t ↔ P v t)) :
    ProposalStoppingRule (fun w => firstRecordTick (P w) (kill w)) := by
  intro w v same
  let x := firstRecordTick (P w) (kill w)
  let y := firstRecordTick (P v) (kill v)
  have kEq : (kill w≤x ∨ kill v≤x) → kill w=kill v := by
    rintro (h|h)
    · exact (stop w v (fun j hj => same j (hj.trans_le h))).symm
    · exact stop v w (fun j hj => (same j (hj.trans_le h)).symm)
  have known' (t) (ht : t≤x) : P w t ↔ P v t :=
    known t w v (fun j hj => same j (hj.trans_le ht))
  have ⟨xle,xno,xyes⟩ := firstRecordTick_spec (P w) (kill w)
  have ⟨yle,yno,yyes⟩ := firstRecordTick_spec (P v) (kill v)
  change x≤kill w at xle
  change y≤kill v at yle
  change y=x
  apply le_antisymm
  · by_contra! h
    have hx : x<kill w := by
      by_contra! z
      have hkill := kEq (Or.inl z)
      omega
    exact yno x h ((known' x le_rfl).mp (xyes hx))
  · by_contra! h
    have hy : y<kill v := by
      by_contra! z
      have hkill := kEq (Or.inr (z.trans h.le))
      omega
    exact xno y h ((known' y h.le).mpr (yyes hy))

/-- Manuscript killing clock: the first splice discrepancy or one of the
active reduced-cap stops. The stop at each active scale tests both its
visit cap and its recorded comparison. -/
noncomputable def radialControllerStop (n : ℕ) (active : Finset ℕ)
    (splice : ℕ → Prop) (cap failure : ℕ → ℕ → Prop) : ℕ :=
  firstRecordTick (fun t => splice t ∨ ∃ b ∈ active, cap b t ∨ failure b t) (n+1)

theorem radialControllerStop_rule {A : Type*} {M : ℕ} (n : ℕ) (active : Finset ℕ)
    (splice : (Fin M → A) → ℕ → Prop) (cap failure : (Fin M → A) → ℕ → ℕ → Prop)
    (knownSplice : ∀ t w v, (∀ j : Fin M, j.val<t → w j=v j) → (splice w t ↔ splice v t))
    (knownCap : ∀ b t w v, (∀ j : Fin M, j.val<t → w j=v j) → (cap w b t ↔ cap v b t))
    (knownFailure : ∀ b t w v, (∀ j : Fin M, j.val<t → w j=v j) →
      (failure w b t ↔ failure v b t)) :
    ProposalStoppingRule (fun w => radialControllerStop n active (splice w) (cap w) (failure w)) := by
  apply firstRecordTick_stop _ (fun _ => n+1)
  · intro _ _ _
    rfl
  · intro t w v h
    simp only [knownSplice t w v h, knownCap _ t w v h, knownFailure _ t w v h]

/-- Inclusive count at proposal tick t. Reaching the cap at t kills the
record at that tick, so its visit is excluded from pre-killing counts. -/
noncomputable def radialVisitCount (X : ℕ → ℝ) (b : ℝ) (t : ℕ) : ℕ := by
  classical
  exact ((Finset.range (t+1)).filter (fun u => X u≤b)).card

theorem radialVisitCount_observed {A : Type*} {M : ℕ} (X : (Fin M → A) → ℕ → ℝ)
    (observed : ∀ t w v, (∀ j : Fin M, j.val<t → w j=v j) → X w t=X v t)
    (b : ℝ) (t : ℕ) (w v : Fin M → A) (h : ∀ j : Fin M, j.val<t → w j=v j) :
    radialVisitCount (X w) b t=radialVisitCount (X v) b t := by
  classical
  unfold radialVisitCount
  congr 1
  apply Finset.filter_congr
  intro u hu
  have ut : u≤t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
  rw [observed u w v (fun j hj => h j (hj.trans_le ut))]

/-- The record stores the proposal tick and dyadic label. After reaching
the target its label freezes, and the clock pads the record at kill. -/
noncomputable def radialRecordStep (X : ℕ → ℝ) (s : ℝ) (kill : ℕ) :
    ℕ × Option ℕ → ℕ × Option ℕ
  | (_, none) => (kill, none)
  | (_, some 0) => (kill, some 0)
  | (t, some (j+1)) =>
    let u := radialNextTick X (labelRadius s (j+1)) t kill
    if u<kill then
      (u, some (if X u≤labelRadius s (j+1)/2 then j else j+2))
    else (kill, none)

noncomputable def radialRecord (X : ℕ → ℝ) (s : ℝ) (kill k : ℕ) :
    ℕ → ℕ × Option ℕ
  | 0 =>
    let t := firstRecordTick (fun u => X u≤labelRadius s k) kill
    (t, if t<kill then some k else none)
  | j+1 => radialRecordStep X s kill (radialRecord X s kill k j)

theorem labelHalf (s : ℝ) (j : ℕ) : labelRadius s (j+1)/2=labelRadius s j := by
  rw [labelRadius_succ]; ring

theorem radialRecordStep_spec (X : ℕ → ℝ) (s : ℝ) (kill : ℕ) (z : ℕ × Option ℕ)
    (ht : z.1≤kill) (live : ∀ j, z.2=some (j+1) → z.1<kill) :
    let v := radialRecordStep X s kill z
    z.1≤v.1 ∧ v.1≤kill ∧ (z.1<kill → z.1<v.1) ∧ radialTransition z.2 v.2 ∧
      (v.2=none → v.1=kill) ∧ (∀ j, v.2=some (j+1) → v.1<kill) := by
  rcases z with ⟨t,a⟩
  cases a with
  | none => simp [radialRecordStep,radialTransition,ht]
  | some j =>
    cases j with
    | zero => simp [radialRecordStep,radialTransition,ht]
    | succ j =>
      have h := live j rfl
      obtain ⟨lo,hi,_,_⟩ := radialNextTick_spec X (labelRadius s (j+1)) t kill h
      dsimp only [radialRecordStep]
      split
      · rename_i prior
        refine ⟨lo.le,hi,fun _ => lo,?_,by simp,fun _ _ => prior⟩
        split <;> simp [radialTransition]
      · exact ⟨h.le,le_rfl,fun _ => h,Or.inl rfl,fun _ => rfl,by simp⟩

theorem radialRecord_valid (X : ℕ → ℝ) (s : ℝ) (kill k : ℕ) (j : ℕ) :
    let z := radialRecord X s kill k j
    z.1≤kill ∧ (z.2=none → z.1=kill) ∧ (∀ l, z.2=some (l+1) → z.1<kill) := by
  induction j with
  | zero =>
    have hs := firstRecordTick_spec (fun u => X u≤labelRadius s k) kill
    dsimp only [radialRecord]
    split
    · rename_i h
      exact ⟨h.le,by simp,fun _ _ => h⟩
    · rename_i h
      exact ⟨hs.1,fun _ => le_antisymm hs.1 (le_of_not_gt h),by simp⟩
  | succ j ih =>
    have h := radialRecordStep_spec X s kill (radialRecord X s kill k j) ih.1 ih.2.2
    exact ⟨h.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩

theorem radialRecord_progress (X : ℕ → ℝ) (s : ℝ) (kill k j : ℕ) :
    min j kill ≤ (radialRecord X s kill k j).1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have valid := radialRecord_valid X s kill k j
    obtain ⟨mono,_,advance,_⟩ :=
      radialRecordStep_spec X s kill (radialRecord X s kill k j) valid.1 valid.2.2
    by_cases h : (radialRecord X s kill k j).1<kill
    · have hj : j≤(radialRecord X s kill k j).1 := by omega
      exact (min_le_left ..).trans (Nat.succ_le_of_lt (hj.trans_lt (advance h)))
    · exact (min_le_right ..).trans ((le_of_not_gt h).trans mono)

private theorem radialRecord_step_live (X : ℕ → ℝ) (s : ℝ) (kill t l : ℕ)
    (alive : t<kill) :
    (radialRecordStep X s kill (t,some (l+1))).1 =
      radialNextTick X (labelRadius s (l+1)) t kill := by
  have ub := (radialNextTick_spec X (labelRadius s (l+1)) t kill alive).2.1
  dsimp only [radialRecordStep]
  split
  · rfl
  · rename_i h
    exact le_antisymm (le_of_not_gt h) ub

/-- The entire state at crossing index j (time and label) is determined by
the proposals already read at its recorded tick. -/
theorem radialRecord_observed {A : Type*} {M : ℕ} (X : (Fin M → A) → ℕ → ℝ)
    (observed : ∀ t w v, (∀ j : Fin M, j.val<t → w j=v j) → X w t=X v t)
    (kill : (Fin M → A) → ℕ) (kstop : ProposalStoppingRule kill) (s : ℝ) (k j : ℕ) :
    ∀ w v, (∀ a : Fin M, a.val<(radialRecord (X w) s (kill w) k j).1 → w a=v a) →
      radialRecord (X v) s (kill v) k j=radialRecord (X w) s (kill w) k j := by
  induction j with
  | zero =>
    intro w v same
    let f := fun q => firstRecordTick (fun t => X q t≤labelRadius s k) (kill q)
    have fs : ProposalStoppingRule f := firstRecordTick_stop _ kill kstop
      (fun t w v h => by rw [observed t w v h])
    have eq : f v=f w := fs w v same
    change (f v, if f v<kill v then some k else none) =
      (f w, if f w<kill w then some k else none)
    rw [eq]
    have bx : f w≤kill w := (firstRecordTick_spec _ _).1
    have by' : f w≤kill v := eq ▸ (firstRecordTick_spec (fun t => X v t≤labelRadius s k) (kill v)).1
    by_cases lx : f w<kill w
    · have ly : f w<kill v := by
        by_contra! h
        have ze := kstop v w (fun a ha => (same a (ha.trans_le h)).symm)
        omega
      simp [lx,ly]
    · have ze := kstop w v (fun a ha => same a (ha.trans_le (le_of_not_gt lx)))
      rw [ze]
  | succ j ih =>
    intro w v same
    let z := radialRecord (X w) s (kill w) k j
    let next := radialRecordStep (X w) s (kill w) z
    have good := radialRecord_valid (X w) s (kill w) k j
    have progress := (radialRecordStep_spec (X w) s (kill w) z good.1 good.2.2).1
    have eq : radialRecord (X v) s (kill v) k j=z :=
      ih w v (fun a ha => same a (ha.trans_le progress))
    change radialRecordStep (X v) s (kill v) (radialRecord (X v) s (kill v) k j)=next
    rw [eq]
    rcases ez : z with ⟨t,l⟩
    have kEq : (kill w≤next.1 ∨ kill v≤next.1) → kill w=kill v := by
      rintro (h|h)
      · exact (kstop w v (fun a ha => same a (ha.trans_le h))).symm
      · exact kstop v w (fun a ha => (same a (ha.trans_le h)).symm)
    cases l with
    | none =>
      have e := kEq (Or.inl (by simp [next,ez,radialRecordStep]))
      simp [next,ez,radialRecordStep,e]
    | some l =>
      cases l with
      | zero =>
        have e := kEq (Or.inl (by simp [next,ez,radialRecordStep]))
        simp [next,ez,radialRecordStep,e]
      | succ l =>
        have lw := good.2.2 l (congrArg Prod.snd ez)
        have liveW : t<kill w := by
          change z.1<kill w at lw
          simpa only [ez] using lw
        have liveV : t<kill v := by
          have g := (radialRecord_valid (X v) s (kill v) k j).2.2 l (by simp [eq,ez])
          simpa [eq,ez] using g
        let u := radialNextTick (X w) (labelRadius s (l+1)) t (kill w)
        have un : next.1=u := by simpa only [next,ez] using radialRecord_step_live (X w) s (kill w) t l liveW
        have ue : radialNextTick (X v) (labelRadius s (l+1)) t (kill v)=u := by
          apply radialNextTick_prefix _ _ _ _ _ _ liveW liveV
          · intro a ha
            exact observed a w v (fun b hb => same b (hb.trans_le (un ▸ ha)))
          · simpa only [un] using kEq
        have xu : X w u=X v u := observed u w v (fun a ha => same a (ha.trans_le un.ge))
        simp only [next,ez,radialRecordStep,ue]
        change (if u<kill v then (u,some (if X v u≤labelRadius s (l+1)/2 then l else l+2)) else (kill v,none)) =
          (if u<kill w then (u,some (if X w u≤labelRadius s (l+1)/2 then l else l+2)) else (kill w,none))
        by_cases h : u<kill w
        · have hv : u<kill v := by
            by_cases uv : u<kill v
            · exact uv
            · have ze := kEq (Or.inr ((le_of_not_gt uv).trans un.ge))
              rwa [← ze]
          simp [h,hv,xu]
        · have e := kEq (Or.inl ((le_of_not_gt h).trans un.ge))
          rw [e,xu]

theorem radialRecord_transition (X : ℕ → ℝ) (s : ℝ) (kill k j : ℕ) :
    radialTransition (radialRecord X s kill k j).2 (radialRecord X s kill k (j+1)).2 := by
  have h := radialRecord_valid X s kill k j
  exact (radialRecordStep_spec X s kill _ h.1 h.2.2).2.2.2.1

/-- Every gap between consecutive records at a live positive label is
strictly inside its annulus. -/
theorem radialRecord_interior (X : ℕ → ℝ) (s : ℝ) (kill k j l t : ℕ)
    (lab : (radialRecord X s kill k j).2=some (l+1))
    (lo : (radialRecord X s kill k j).1<t) (hi : t<(radialRecord X s kill k (j+1)).1) :
    labelRadius s l<X t ∧ X t<2*labelRadius s (l+1) := by
  let z := radialRecord X s kill k j
  have e : z=(z.1,some (l+1)) := Prod.ext rfl lab
  have alive := (radialRecord_valid X s kill k j).2.2 l lab
  change t<(radialRecordStep X s kill z).1 at hi
  rw [e,radialRecord_step_live _ _ _ _ _ alive] at hi
  have bound := (radialNextTick_spec X (labelRadius s (l+1)) z.1 kill alive).2.2.1 t lo hi
  rwa [labelHalf] at bound

theorem radialRecord_overshoot (X : ℕ → ℝ) (s D : ℝ) (kill k : ℕ)
    (hs : 0<s) (hD : D<s) (D0 : 0≤D) (near : labelRadius s k≤X 0)
    (step : ∀ t, |X (t+1)-X t|≤D) (j l : ℕ)
    (lab : (radialRecord X s kill k j).2=some l)
    (alive : (radialRecord X s kill k j).1<kill) :
    |X (radialRecord X s kill k j).1-labelRadius s l|≤D := by
  induction j generalizing l with
  | zero =>
    let u := firstRecordTick (fun t => X t≤labelRadius s k) kill
    change u<kill at alive
    have eq : k=l := by simpa [radialRecord,u,alive] using lab
    subst l
    have hit : X u≤labelRadius s k :=
      (firstRecordTick_spec (fun t => X t≤labelRadius s k) kill).2.2 alive
    change |X u-labelRadius s k|≤D
    cases h : u with
    | zero =>
      have he : X u=labelRadius s k := le_antisymm hit (by simpa [h] using near)
      simpa only [h,sub_self,abs_zero] using (show |X u-labelRadius s k|≤D by rw [he,sub_self,abs_zero]; exact D0)
    | succ t =>
      have pre := (firstRecordTick_spec (fun t => X t≤labelRadius s k) kill).2.1 t (by omega : t<u)
      have st := abs_le.mp (step t)
      rw [h] at hit
      rw [abs_le]
      exact ⟨by linarith only [lt_of_not_ge pre,st.1],by linarith only [hit,D0]⟩
  | succ j ih =>
    let z := radialRecord X s kill k j
    have valid := radialRecord_valid X s kill k j
    change (radialRecordStep X s kill z).2=some l at lab
    change (radialRecordStep X s kill z).1<kill at alive
    change |X (radialRecordStep X s kill z).1-labelRadius s l|≤D
    rcases ez : z with ⟨t,o⟩
    try rw [ez] at lab
    try rw [ez] at alive
    cases o with
    | none => simp [radialRecordStep] at alive
    | some q =>
      cases q with
      | zero => simp [radialRecordStep] at alive
      | succ q =>
        let r := labelRadius s (q+1)
        let u := radialNextTick X r t kill
        have oldLabel : z.2=some (q+1) := congrArg Prod.snd ez
        have oldLive : z.1<kill := valid.2.2 q oldLabel
        have prevLive : t<kill := by simpa only [ez] using oldLive
        have atPrev : |X z.1-labelRadius s (q+1)|≤D := ih (q+1) oldLabel oldLive
        have prevBound : |X t-r|≤D := by simpa only [ez,r] using atPrev
        have uLive : u<kill := by simpa [radialRecord_step_live X s kill t q prevLive,u,r] using alive
        have ⟨next,_,mid,exit⟩ := radialNextTick_spec X r t kill prevLive
        change t<u at next
        have rmin : s≤r/2 := by
          dsimp [r]
          rw [labelHalf]
          simpa [labelRadius] using labelRadius_mono hs.le (Nat.zero_le q)
        have pred : r/2<X (u-1) ∧ X (u-1)<2*r := by
          rcases lt_or_eq_of_le (show t≤u-1 by omega) with before | equal
          · exact mid _ before (by omega)
          · rw [← equal]
            have h := abs_le.mp prevBound
            constructor <;> linarith only [h.1,h.2,rmin,hD,hs]
        have st := step (u-1)
        rw [Nat.sub_add_cancel (by omega : 1≤u)] at st
        have geo := radialBoundaryOvershoot r _ _ D pred.1 pred.2 st
        have e := exit uLive
        by_cases inside : X u≤r/2
        · have h : q=l := by simpa [radialRecordStep,r,u,uLive,inside] using lab
          subst l
          simpa [radialRecord,ez,radialRecordStep,r,u,uLive,inside,labelHalf] using geo.1 inside
        · have h : q+2=l := by simpa [radialRecordStep,r,u,uLive,inside] using lab
          subst l
          rw [radialRecord_step_live X s kill t q prevLive,labelRadius_succ s (q+1)]
          exact geo.2 (e.resolve_left inside)

/-- A finite encoding of the same time and prefix used by the stopped
proposal coupling. Unread rows carry no data. -/
def finiteRecordHistory {A : Type*} {M N : ℕ} (τ : (Fin M → A) → ℕ)
    (bound : ∀ w, τ w≤N) (w : Fin M → A) : Fin (N+1) × (Fin M → Option A) :=
  (⟨τ w,Nat.lt_succ_of_le (bound w)⟩,fun j => if j.val<τ w then some (w j) else none)

theorem finiteRecordHistory_eq {A : Type*} {M N : ℕ} (τ : (Fin M → A) → ℕ)
    (bound : ∀ w, τ w≤N) (stop : ProposalStoppingRule τ) (w v : Fin M → A) :
    finiteRecordHistory τ bound v=finiteRecordHistory τ bound w ↔
      ∀ j : Fin M, j.val<τ w → v j=w j := by
  constructor
  · intro eq j hj
    have te : τ v=τ w := congrArg (fun a => a.1.val) eq
    have row := congrFun (congrArg Prod.snd eq) j
    simpa [finiteRecordHistory,te,hj] using row
  · intro h
    have te : τ v=τ w := stop w v (fun j hj => (h j hj).symm)
    apply Prod.ext
    · exact Fin.ext te
    · funext j
      by_cases hj : j.val<τ w
      · simp [finiteRecordHistory,te,hj,h j hj]
      · simp [finiteRecordHistory,te,hj]

theorem finiteRecordHistory_atom {A : Type*} {M N : ℕ} (τ : (Fin M → A) → ℕ)
    (bound : ∀ w, τ w≤N) (stop : ProposalStoppingRule τ) (w : Fin M → A) (fit : τ w≤M) :
    {v | finiteRecordHistory τ bound v=finiteRecordHistory τ bound w} =
      stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w} := by
  rw [stoppedHistoryAtom τ stop w fit]
  ext v
  change (finiteRecordHistory τ bound v=finiteRecordHistory τ bound w) ↔
    proposalPrefix (τ w) fit v=proposalPrefix (τ w) fit w
  rw [finiteRecordHistory_eq τ bound stop]
  constructor
  · intro h
    funext j
    exact h (Fin.castLE fit j) j.isLt
  · intro h j hj
    exact congrFun h ⟨j.val,hj⟩

/-- The event of a recorded inward transition is contained in the exact
annulus event on the corresponding elapsed proposal interval. -/
theorem radialRecord_inward (X : ℕ → ℝ) (s D : ℝ) (kill k j l N : ℕ)
    (hs : 0<s) (hD : D<s) (D0 : 0≤D) (near : labelRadius s k≤X 0)
    (step : ∀ t, |X (t+1)-X t|≤D) (bound : kill≤N+1)
    (label : (radialRecord X s kill k j).2=some (l+1))
    (inside : (radialRecord X s kill k (j+1)).2=some l) :
    let a := (radialRecord X s kill k j).1
    inwardAtTicks (fun t => X (a+⌊t⌋₊)/labelRadius s (l+1)) (kill-a) N (1/2) 2 := by
  let z := radialRecord X s kill k j
  let a := z.1
  let r := labelRadius s (l+1)
  have zEq : z=(a,some (l+1)) := Prod.ext rfl label
  have alive : a<kill := (radialRecord_valid X s kill k j).2.2 l label
  let u := radialNextTick X r a kill
  have timing := radialNextTick_spec X r a kill alive
  have ua : a<u := timing.1
  change (radialRecordStep X s kill z).2=some l at inside
  rw [zEq] at inside
  have uLive : u<kill := by
    by_cases h : u<kill
    · exact h
    · simp [radialRecordStep,r,u,h] at inside
  have crossed : X u≤r/2 := by
    by_contra! h
    have nh : ¬ X u≤r/2 := not_le_of_gt h
    have ne : l+2≠l := by omega
    simp [radialRecordStep,r,u,uLive,nh,ne] at inside
  have startBound := abs_le.mp (radialRecord_overshoot X s D kill k hs hD D0 near step j (l+1) label alive)
  have rLarge : s≤r := by
    simpa [labelRadius] using labelRadius_mono hs.le (Nat.zero_le (l+1))
  have elapsed : ((u-a:ℕ):ℝ)≤N := by
    have un : u≤N := by omega
    exact_mod_cast (Nat.sub_le u a).trans un
  have ut : a+(u-a)=u := Nat.add_sub_of_le ua.le
  apply firstInwardBoundaryEvent (fun t => X (a+t)) r N (labelRadius_pos hs _) (u-a) (kill-a) elapsed
    (by omega : u-a<kill-a) (by change X (a+(u-a))≤r/2; rwa [ut])
  intro t ht
  by_cases zero : t=0
  · subst t
    simp only [Nat.add_zero]
    change -D≤X a-r ∧ X a-r≤D at startBound
    linarith only [startBound.2,hD,rLarge]
  · exact (timing.2.2.1 (a+t) (by omega) (by omega)).2

/-- The first-test expression is precisely the minimum of the manuscript's
global splice stop and its active local stops. -/
theorem radialControllerStop_min (n : ℕ) (active : Finset ℕ)
    (splice : ℕ → Prop) (cap failure : ℕ → ℕ → Prop) (t : ℕ) :
    t<radialControllerStop n active splice cap failure ↔
      t<firstRecordTick splice (n+1) ∧
        ∀ b ∈ active, t<firstRecordTick (fun u => cap b u ∨ failure b u) (n+1) := by
  constructor
  · intro h
    have no := (firstRecordTick_spec (fun u => splice u ∨ ∃ b∈active, cap b u ∨ failure b u) (n+1))
    have bound : t<n+1 := h.trans_le no.1
    constructor
    · by_contra! late
      have yes := (firstRecordTick_spec splice (n+1)).2.2 (late.trans_lt bound)
      exact no.2.1 _ (late.trans_lt h) (Or.inl yes)
    · intro b hb
      by_contra! late
      have yes := (firstRecordTick_spec (fun u => cap b u ∨ failure b u) (n+1)).2.2
        (late.trans_lt bound)
      exact no.2.1 _ (late.trans_lt h) (Or.inr ⟨b,hb,yes⟩)
  · rintro ⟨global,localStops⟩
    by_contra! late
    have bound := (firstRecordTick_spec splice (n+1)).1
    have yes := (firstRecordTick_spec (fun u => splice u ∨ ∃ b∈active, cap b u ∨ failure b u) (n+1)).2.2
      (late.trans_lt (global.trans_le bound))
    exact yes.elim (fun h => (firstRecordTick_spec splice (n+1)).2.1 _ (late.trans_lt global) h)
      (fun ⟨b,hb,h⟩ => (firstRecordTick_spec (fun u => cap b u ∨ failure b u) (n+1)).2.1 _
        (late.trans_lt (localStops b hb)) h)

set_option maxHeartbeats 1800000 in
/-- Recover the inverse-square hitting estimate from conditional annulus
bounds on the observed proposal histories of the constructed record. -/
theorem radialRecordHitBound {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {M : ℕ} (μ : Measure (Fin M → A)) [IsProbabilityMeasure μ]
    (X : (Fin M → A) → ℕ → ℝ) (kill : (Fin M → A) → ℕ) (n : ℕ)
    (fit : n+1≤M) (bound : ∀ w, kill w≤n+1) (stop : ProposalStoppingRule kill)
    (observed : ∀ t w v, (∀ j : Fin M, j.val<t → w j=v j) → X w t=X v t)
    (s D C K R : ℝ) (k : ℕ) (hs : 0<s) (hD : D<s) (D0 : 0≤D)
    (hC : 0≤C) (hK : 0≤K) (small : K*s^(-0.01:ℝ)≤1/2)
    (credit : (15/4)*C≤K*((4/5)*(2:ℝ)^(0.01:ℝ)+(1/5)*(2:ℝ)^(-0.01:ℝ)-1))
    (near : ∀ w, labelRadius s k≤X w 0) (hR : 0<R) (rel : R≤2*labelRadius s k)
    (step : ∀ w t, |X w (t+1)-X w t|≤D)
    (annulus : ∀ j<n+1, ∀ w l,
      (radialRecord (X w) s (kill w) k j).2=some (l+1) →
      let clock := fun v => (radialRecord (X v) s (kill v) k j).1
      let E := stoppedProposalHistory clock ⁻¹' {stoppedProposalHistory clock w}
      μ E≠0 →
      (ProbabilityTheory.cond μ E)
        {v | inwardAtTicks (fun t => X v (clock w+⌊t⌋₊)/labelRadius s (l+1))
          (kill v-clock w) n (1/2) 2} ≤ ENNReal.ofReal (1/5+C*(labelRadius s (l+1))^(-0.01:ℝ))) :
    μ.real {w | ∃ t, t<kill w ∧ X w t≤s}≤8*(s/R)^2 := by
  classical
  let Z := fun w => radialRecord (X w) s (kill w) k
  let clock := fun j w => (Z w j).1
  let L := fun w j => (Z w j).2
  have cBound j (w) : clock j w≤n+1 := (radialRecord_valid (X w) s (kill w) k j).1.trans (bound w)
  have cStop j : ProposalStoppingRule (clock j) :=
    fun w v same => congrArg Prod.fst (radialRecord_observed X observed kill stop s k j w v same)
  let history := fun j => finiteRecordHistory (clock j) (cBound j)
  let label := fun j h =>
    if h' : ∃ w, history j w=h then L h'.choose j else none
  have equal j w v (e : history j v=history j w) : Z v j=Z w j :=
    radialRecord_observed X observed kill stop s k j w v
      (fun t ht => ((finiteRecordHistory_eq (clock j) (cBound j) (cStop j) w v).mp e t ht).symm)
  have reads j w : label j (history j w)=L w j := by
    let h : ∃ v, history j v=history j w := ⟨w,rfl⟩
    dsimp only [label]
    rw [dif_pos h]
    exact congrArg Prod.snd (equal j w h.choose h.choose_spec)
  have dyadic : μ.real {w | ∃ j≤n+1, L w j=some 0}≤2*(s/labelRadius s k)^2 := by
    simp_rw [← reads]
    apply radialHittingProbability μ history label s K C hs hK hC small credit k (n+1)
    · intro w
      rw [reads]
      dsimp only [L,Z,radialRecord]
      split
      · exact Or.inl rfl
      · exact Or.inr rfl
    · intro j _ w
      rw [reads, reads]
      exact radialRecord_transition (X w) s (kill w) k j
    · intro j hj h l hl E A' pos
      have repr : ∃ w, history j w=h := by
        by_contra! non
        have empty : E=∅ := by ext w; simp [E,non w]
        exact pos (by rw [empty,measure_empty])
      obtain ⟨w,hw⟩ := repr
      have cur : L w j=some (l+1) := by rwa [← hw,reads] at hl
      have hist : E=stoppedProposalHistory (clock j) ⁻¹' {stoppedProposalHistory (clock j) w} := by
        change {v | history j v=h} = _
        rw [← hw]
        exact finiteRecordHistory_atom (clock j) (cBound j) (cStop j) w ((cBound j w).trans fit)
      let B := {v | inwardAtTicks (fun t => X v (clock j w+⌊t⌋₊)/labelRadius s (l+1))
          (kill v-clock j w) n (1/2) 2}
      refine ⟨B,?_,?_⟩
      · intro v hv
        have he : history j v=history j w := hv.1.trans hw.symm
        have ze := equal j w v he
        have cEq : clock j v=clock j w := congrArg Prod.fst ze
        have active : L v j=some (l+1) := (congrArg Prod.snd ze).trans cur
        have after : L v (j+1)=some l := by simpa only [A',mem_setOf_eq,reads] using hv.2
        have ev := radialRecord_inward (X v) s D (kill v) k j l n hs hD D0 (near v) (step v)
          (bound v) active after
        change inwardAtTicks (fun t => X v (clock j v+⌊t⌋₊)/labelRadius s (l+1))
          (kill v-clock j v) n (1/2) 2 at ev
        rwa [cEq] at ev
      · rw [hist]
        exact annulus j hj w l cur (hist ▸ pos)
  apply physicalRadialHittingProbability μ X L (fun w j => clock j w) kill (n+1)
    s D (labelRadius s k) R hs hD (labelRadius_pos hs _) hR rel _ _ _ _ _ dyadic
  · intro w t ht
    apply radialTargetNeedsCrossing s hs k
    exact lt_of_not_ge ((firstRecordTick_spec (fun u => X w u≤labelRadius s k) (kill w)).2.1 t ht)
  · intro w
    have h := radialRecord_progress (X w) s (kill w) k (n+1+1)
    rwa [min_eq_right (by have := bound w; omega)] at h
  · intro w j _ dead
    exact ((radialRecord_valid (X w) s (kill w) k j).2.1 dead).ge
  · intro w j _ l lab
    exact radialRecord_overshoot (X w) s D (kill w) k hs hD D0 (near w) (step w) j _ lab
      ((radialRecord_valid (X w) s (kill w) k j).2.2 l lab)
  · intro w j _ l lab u lo hi _
    exact (radialRecord_interior (X w) s (kill w) k j l u lab lo hi).1


/-- Starting from a live positive label, a transition at the killing tick
has no arrival label, including when the path is on an annulus boundary. -/
theorem radialRecord_kill_priority (X : ℕ → ℝ) (s : ℝ) (kill k j l : ℕ)
    (live : (radialRecord X s kill k j).2=some (l+1))
    (tie : (radialRecord X s kill k (j+1)).1=kill) :
    (radialRecord X s kill k (j+1)).2=none := by
  let z := radialRecord X s kill k j
  have e : z=(z.1,some (l+1)) := Prod.ext rfl live
  change (radialRecordStep X s kill z).1=kill at tie
  change (radialRecordStep X s kill z).2=none
  rw [e] at tie ⊢
  simp only [radialRecordStep] at tie ⊢
  split at tie <;> rename_i h
  · exact (not_lt_of_ge tie.ge h).elim
  · simp [h]

theorem radialRecord_preKillCoverage (X : ℕ → ℝ) (s : ℝ) (kill k n t : ℕ)
    (bound : kill≤n+1) (alive : t<kill) :
    let Z := radialRecord X s kill k
    (t<(Z 0).1 ∧ labelRadius s k<X t) ∨
      ∃ j≤n+1, (Z j).1≤t ∧ t<(Z (j+1)).1 ∧ (Z j).2≠none := by
  let Z := radialRecord X s kill k
  by_cases start : t<(Z 0).1
  · exact Or.inl ⟨start,lt_of_not_ge
      ((firstRecordTick_spec (fun u => X u≤labelRadius s k) kill).2.1 t start)⟩
  · have last' : kill≤(Z (n+1+1)).1 := by
      have p := radialRecord_progress X s kill k (n+1+1)
      rwa [min_eq_right (by omega)] at p
    let P := fun j => t<(Z j).1
    have ex : ∃ j, P j := ⟨n+1+1,alive.trans_le last'⟩
    let j := Nat.find ex
    have jp : P j := Nat.find_spec ex
    have jn : j≤n+1+1 := Nat.find_min' ex (alive.trans_le last')
    have jpos : 0<j := by
      by_contra! q
      have z : j=0 := by omega
      exact start (z ▸ jp)
    let i := j-1
    have ij : i+1=j := Nat.sub_add_cancel jpos
    have low : (Z i).1≤t := le_of_not_gt (Nat.find_min ex (by omega : i<j))
    have live : (Z i).2≠none := fun h =>
      not_lt_of_ge (((radialRecord_valid X s kill k i).2.1 h).ge.trans low) alive
    exact Or.inr ⟨i,by omega,low,ij ▸ jp,live⟩

theorem proposalStepBound {d : ℕ} {I L : Type*} (T : Table (Cell d) I L) (i : I)
    (J : ℝ) (J0 : 0≤J) (edge : ∀ i l u b, T i l=some (u,b) → ‖u‖≤J)
    (w : List (Rows I L)) (t : ℕ) : ‖pos T i w (t+1)-pos T i w t‖≤J := by
  classical
  by_cases ht : t<w.length
  · rw [pos, pos, List.take_succ_eq_append_getElem ht, run, List.foldl_append]
    let z := run T (0,i,∅) (w.take t)
    change ‖(tick T w[t] z).1-z.1‖≤J
    simp only [tick,add_sub_cancel_left]
    unfold localTick
    split
    · simpa using J0
    · rename_i u b h
      dsimp only
      split
      · exact edge _ _ _ _ h
      · simpa using J0
  · have h : w.length≤t := Nat.le_of_not_gt ht
    simp [pos,List.take_of_length_le h,List.take_of_length_le (h.trans (Nat.le_succ _)),J0]

theorem proposalReadPrefix_eq {A : Type*} {M : ℕ} (t : ℕ) (w v : Fin M → A)
    (past : ∀ j : Fin M, j.val<t → w j=v j) :
    (List.ofFn w).take t=(List.ofFn v).take t := by
  by_cases ht : t≤M
  · rw [← prefixList ht w,← prefixList ht v]
    congr 1
    funext j
    exact past (Fin.castLE ht j) j.isLt
  · have eq : w=v := funext fun j => past j (j.isLt.trans_le (Nat.le_of_not_ge ht))
    rw [eq]

/-- The global comparison check uses all splices through the current tick.
The actual path retains its marks, and the suffix starts with empty marks
from the type reached at its cut. -/
noncomputable def radialSpliceFailure {d : ℕ} {I L : Type*} (T : Table (Cell d) I L)
    (i : I) (n : ℕ) (prefixRows : List (Rows I L)) : Prop :=
  ∃ j≤prefixRows.length,
    let state := run T (0,i,∅) (prefixRows.take j)
    ‖pos T i prefixRows prefixRows.length-state.1-
      pos T state.2.1 (prefixRows.drop j) (prefixRows.length-j)‖>(n:ℝ)^(0.06:ℝ)

/-- The actual proposal-clock sigma: global splice failure or a local
cap/comparison stop. Local comparison failure is supplied as a test of
the observed prefix, with controller data fixed. -/
noncomputable def proposalSigma {d : ℕ} {I L : Type*} (T : Table (Cell d) I L)
    (i : I) (x : Cell d) (n : ℕ) (active : Finset ℕ) (cap : ℕ → ℕ)
    (localFailure : ℕ → List (Rows I L) → Prop) {M : ℕ} (w : Fin M → Rows I L) : ℕ :=
  radialControllerStop n active
    (fun t => radialSpliceFailure T i n ((List.ofFn w).take t))
    (fun b t => cap b ≤ radialVisitCount (fun u => ‖pos T i (List.ofFn w) u-x‖) b t)
    (fun b t => localFailure b ((List.ofFn w).take t))

theorem proposalSigma_stop {d : ℕ} {I L : Type*} (T : Table (Cell d) I L)
    (i : I) (x : Cell d) (n : ℕ) (active : Finset ℕ) (cap : ℕ → ℕ)
    (localFailure : ℕ → List (Rows I L) → Prop) (M : ℕ) :
    ProposalStoppingRule (fun w : Fin M → Rows I L => proposalSigma T i x n active cap localFailure w) := by
  apply radialControllerStop_rule
  · intro t w v past
    rw [proposalReadPrefix_eq t w v past]
  · intro b t w v past
    have reads (u) (w v : Fin M → Rows I L) (h : ∀ j : Fin M, j.val<u → w j=v j) :
        ‖pos T i (List.ofFn w) u-x‖=‖pos T i (List.ofFn v) u-x‖ := by
      unfold pos
      rw [proposalReadPrefix_eq u w v h]
    rw [radialVisitCount_observed _ reads b t w v past]
  · intro b t w v past
    rw [proposalReadPrefix_eq t w v past]

set_option maxHeartbeats 1400000 in
/-- The stopped inverse-square estimate on the actual ORRW proposal word.
The sole probabilistic input is the conditional annulus estimate at the
observed live crossings; all clock and coverage obligations are proved. -/
theorem proposalSigmaHitBound {d : ℕ} {I L : Type*} [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (T : Table (Cell d) I L) (i : I)
    (W : Matrix (Fin d) (Fin d) ℝ) (x : Cell d) (n M : ℕ) (fit : n+1≤M)
    (a : ℝ≥0∞) (ha : a≤1) (active : Finset ℕ) (cap : ℕ → ℕ)
    (localFailure : ℕ → List (Rows I L) → Prop)
    (s J C K R : ℝ) (k : ℕ) (hs : 0<s) (large : 2*J<s) (J0 : 0≤J)
    (edge : ∀ i l u b, T i l=some (u,b) → ‖u‖≤J)
    (whiten : ∀ u : Cell d, ‖Matrix.toEuclideanLin W u‖≤2*‖u‖)
    (hC : 0≤C) (hK : 0≤K) (small : K*s^(-0.01:ℝ)≤1/2)
    (credit : (15/4)*C≤K*((4/5)*(2:ℝ)^(0.01:ℝ)+(1/5)*(2:ℝ)^(-0.01:ℝ)-1))
    (near : labelRadius s k≤‖Matrix.toEuclideanLin W (-x)‖) (hR : 0<R)
    (scale : R≤2*labelRadius s k) :
    let X := fun (w : Fin M → Rows I L) t => ‖Matrix.toEuclideanLin W (pos T i (List.ofFn w) t-x)‖
    let kill := fun w : Fin M → Rows I L => proposalSigma T i x n active cap localFailure w
    let μ := words (tickLaw I L a ha) M
    (∀ j<n+1, ∀ w l, (radialRecord (X w) s (kill w) k j).2=some (l+1) →
      let clock := fun v => (radialRecord (X v) s (kill v) k j).1
      let E := stoppedProposalHistory clock ⁻¹' {stoppedProposalHistory clock w}
      μ E≠0 →
      (ProbabilityTheory.cond μ E)
        {v | inwardAtTicks (stoppedRadius T i W x (labelRadius s (l+1)) (clock w) v)
          (kill v-clock w) n (1/2) 2} ≤ ENNReal.ofReal (1/5+C*(labelRadius s (l+1))^(-0.01:ℝ))) →
    μ.real {w | ∃ t, t<kill w ∧ X w t≤s}≤8*(s/R)^2 := by
  classical
  intro X kill μ annulus
  have obs : ∀ t w v, (∀ j : Fin M, j.val<t → w j=v j) → X w t=X v t :=
    proposalRadiusObserved T i W x
  have bound (w) : kill w≤n+1 := (firstRecordTick_spec _ _).1
  have init (w) : labelRadius s k≤X w 0 := by
    simpa only [X,pos,List.take_zero,run,List.foldl_nil,zero_sub] using near
  have jump (w) (t) : |X w (t+1)-X w t|≤2*J :=
    radialNormStep W x _ _ J whiten (proposalStepBound T i J J0 edge (List.ofFn w) t)
  refine radialRecordHitBound μ X kill n fit bound (proposalSigma_stop T i x n active cap localFailure M)
    obs s (2*J) C K R k hs large (by positivity) hC hK small credit init hR scale jump ?_
  intro j hj w l lab clock E pos
  apply (measure_mono ?_).trans (annulus j hj w l lab pos)
  intro v hv
  obtain ⟨q,hq,hkill,hit,outer⟩ := hv
  refine ⟨q,hq,hkill,?_,?_⟩
  · rw [stoppedRadius_atTick]
    simpa only [Nat.floor_natCast,X] using hit
  · intro u hu
    rw [stoppedRadius_atTick]
    simpa only [Nat.floor_natCast,X] using outer u hu

#print axioms radialControllerStop_min
#print axioms radialRecord_observed
#print axioms radialRecord_preKillCoverage
#print axioms radialRecord_kill_priority
#print axioms radialRecordHitBound
#print axioms proposalSigma_stop
#print axioms proposalSigmaHitBound

end ORRW.Theorem11.Coupling
