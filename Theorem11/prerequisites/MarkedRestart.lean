import GreenTelescope

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical BigOperators ENNReal NNReal
namespace ORRW.Theorem11.Coupling

open ProposalArrays PathMaximum TypeSynchronization

/-- Initial marked edges have both cell coordinates in the recorded trace. -/
def MarkSupport {G I : Type*} (A : Set G) (H : Marks G I) : Prop :=
  ∀ p q : G×I, s(p,q)∈H → p.1∈A ∧ q.1∈A

/-- Translate the initial extra marks into coordinates relative to the
current common cell of the coupled paths. -/
noncomputable def transportedMarks {G I : Type*} [AddCommGroup G] (x : G)
    (H : Marks G I) : Marks G I := by
  classical
  exact H.image (Sym2.map (fun v => (v.1-x,v.2)))

theorem transportedMarks_zero {G I : Type*} [AddCommGroup G] (H : Marks G I) :
    transportedMarks (0:G) H=H := by
  classical
  unfold transportedMarks
  have e : (fun v : G×I => (v.1-(0:G),v.2))=id := by funext v; simp
  rw [e,Sym2.map_id,Finset.image_id]

theorem transportedMarks_add {G I : Type*} [AddCommGroup G] (x d : G) (H : Marks G I) :
    transportedMarks d (transportedMarks x H)=transportedMarks (x+d) H := by
  classical
  unfold transportedMarks
  rw [Finset.image_image]
  congr 1
  funext e
  rw [Function.comp_apply,Sym2.map_map]
  congr 1
  funext v
  simp [Function.comp_def,sub_sub]

theorem transportedMarks_edge {G I : Type*} [AddCommGroup G] (x d : G) (i j : I)
    (H : Marks G I) (A : Set G) (support : MarkSupport A H) (outside : x∉A) :
    s((0,i),(d,j))∉transportedMarks x H := by
  classical
  intro mem
  obtain ⟨e,eh,he⟩ := Finset.mem_image.mp mem
  let f : G × I → G × I := fun v => (v.1+x,v.2)
  have eq := congrArg (Sym2.map f) he
  have comp : f ∘ (fun v : G×I => (v.1-x,v.2))=id := by
    funext v
    simp [f,Function.comp_def]
  rw [Sym2.map_map,comp,Sym2.map_id] at eq
  have ei : e=s((x,i),(d+x,j)) := by simpa [f] using eq
  exact outside (support _ _ (ei ▸ eh)).1

/-- Rows selected at an old cell are safe when the label is unused or the
coin would have accepted a fresh edge. -/
def RestartSafe {G I L : Type*} (T : Table G I L) (i : I) (r : Rows I L) : Prop :=
  T i (r i).1=none ∨ (r i).2=true

/-- Under the common proposal, extra marks move along with the origin,
and the marked and fresh states have exactly the same current vertex. -/
theorem markedRestart_tick {G I L : Type*} [AddCommGroup G] (T : Table G I L)
    (x : G) (i : I) (H F : Marks G I) (A : Set G) (support : MarkSupport A H)
    (r : Rows I L) (safe : x∈A → RestartSafe T i r) :
    let fresh := tick T r (x,i,F)
    tick T r (x,i,F∪transportedMarks x H) =
      (fresh.1,fresh.2.1,fresh.2.2∪transportedMarks fresh.1 H) := by
  classical
  cases label : T i (r i).1 with
  | none => simp [tick,localTick,label]
  | some move =>
    rcases move with ⟨d,j⟩
    let e : Sym2 (G×I) := s((0,i),(d,j))
    have accept : (e∈F∪transportedMarks x H ∨ (r i).2=true) ↔
        (e∈F ∨ (r i).2=true) := by
      by_cases inA : x∈A
      · have bit := (safe inA).resolve_left (by simp [label])
        simp [bit]
      · have absent : e∉transportedMarks x H := transportedMarks_edge x d i j H A support inA
        simp [absent]
    have update : (insert e (F∪transportedMarks x H)).image
        (Sym2.map (fun v : G×I => (v.1-d,v.2))) =
        (insert e F).image (Sym2.map (fun v : G×I => (v.1-d,v.2)))∪transportedMarks (x+d) H := by
      rw [← Finset.insert_union,Finset.image_union]
      exact congrArg (_ ∪ ·) (transportedMarks_add x d H)
    have edgeEq : s((0,i),(d,j))=e := rfl
    simp only [tick,localTick,label,edgeEq,accept]
    by_cases good : e∈F ∨ (r i).2=true
    · simp [good,update]
    · simp [good]

/-- Reference state at a proposal tick. The path begins with empty marks. -/
noncomputable def retryReference {G I L : Type*} [AddCommGroup G] (T : Table G I L)
    (i : I) {m : ℕ} (w : Fin m → Rows I L) (t : ℕ) : G × I × Marks G I :=
  run T (0,i,∅) ((List.ofFn w).take t)

theorem retryReference_succ {G I L : Type*} [AddCommGroup G] (T : Table G I L)
    (i : I) {m : ℕ} (w : Fin m → Rows I L) (j : Fin m) :
    retryReference T i w (j.val+1)=tick T (w j) (retryReference T i w j.val) := by
  simp [retryReference,List.take_succ_eq_append_getElem (show j.val<(List.ofFn w).length by simp),
    run,List.foldl_append]

/-- On the prescribed safe rows the marked walk agrees with the fresh
reference through every prefix, including the step at which it stops. -/
theorem markedRestart_prefix {G I L : Type*} [AddCommGroup G] (T : Table G I L)
    (i : I) (H : Marks G I) (A : Set G) (support : MarkSupport A H)
    {m : ℕ} (w : Fin m → Rows I L)
    (safe : ∀ j : Fin m, (retryReference T i w j).1∈A →
      RestartSafe T (retryReference T i w j).2.1 (w j)) (t : ℕ) (tm : t≤m) :
    let z := retryReference T i w t
    run T (0,i,H) ((List.ofFn w).take t) =
      (z.1,z.2.1,z.2.2∪transportedMarks z.1 H) := by
  induction t with
  | zero => simp [retryReference,run,transportedMarks_zero]
  | succ t ih =>
    let j : Fin m := ⟨t,by omega⟩
    let z := retryReference T i w t
    change run T (0,i,H) ((List.ofFn w).take (t+1)) =
      ((retryReference T i w (t+1)).1,(retryReference T i w (t+1)).2.1,
        (retryReference T i w (t+1)).2.2∪transportedMarks (retryReference T i w (t+1)).1 H)
    have next : retryReference T i w (t+1)=tick T (w j) z := retryReference_succ T i w j
    have marked : run T (0,i,H) ((List.ofFn w).take (t+1)) =
        tick T (w j) (run T (0,i,H) ((List.ofFn w).take t)) := by
      rw [List.take_succ_eq_append_getElem (show t<(List.ofFn w).length by simp; omega)]
      simp [run,List.foldl_append,j]
    rw [next,marked,ih (by omega)]
    exact markedRestart_tick T z.1 z.2.1 H z.2.2 A support (w j) (safe j)

/-- A full reference-state history fixes a rectangle of admissible rows.
The rows at different times therefore factor on a specified history. -/
theorem retryPathRectangle {G I L : Type*} [AddCommGroup G] (T : Table G I L)
    (i : I) {m : ℕ} (w : Fin m → Rows I L)
    (s : ℕ → G×I×Marks G I) (zero : s 0=(0,i,∅)) :
    (∀ t≤m, retryReference T i w t=s t) ↔
      ∀ j : Fin m, tick T (w j) (s j)=s (j.val+1) := by
  constructor
  · intro path j
    rw [← path j j.isLt.le,← path (j.val+1) j.isLt, retryReference_succ]
  · intro rows t ht
    induction t with
    | zero => simpa [retryReference,run] using zero.symm
    | succ t ih =>
      let j : Fin m := ⟨t,by omega⟩
      have e : retryReference T i w (t+1)=tick T (w j) (retryReference T i w t) :=
        retryReference_succ T i w j
      rw [e,ih (by omega)]
      exact rows j


private noncomputable def retryRowStep {G I L : Type*} [AddCommGroup G]
    (T : Table G I L) (s : G×I×Marks G I) (r : L×Bool) : G×I×Marks G I :=
  tick T (fun _ => r) s

private theorem retryRow_eval {G I L : Type*} [AddCommGroup G]
    (T : Table G I L) (s : G×I×Marks G I) (r : Rows I L) :
    retryRowStep T s (r s.2.1)=tick T r s := by
  cases s
  rfl

private theorem retryFalse_step {G I L : Type*} [AddCommGroup G]
    (T : Table G I L) (z : G×I×Marks G I) (l : L) :
    retryRowStep T z (l,false)=z ∨
      retryRowStep T z (l,false)=retryRowStep T z (l,true) := by
  classical
  rcases z with ⟨x,i,F⟩
  cases h : T i l with
  | none => exact Or.inl (by simp [retryRowStep,tick,localTick,h])
  | some pair =>
    rcases pair with ⟨d,j⟩
    by_cases e : s((0,i),(d,j))∈F
    · exact Or.inr (by simp [retryRowStep,tick,localTick,h,e])
    · exact Or.inl (by simp [retryRowStep,tick,localTick,h,e])

private theorem retryTrue_hold {G I L : Type*} [AddCommGroup G] (T : Table G I L)
    (noLoop : ∀ i l, T i l≠some (0,i)) (z : G×I×Marks G I) (l : L) :
    retryRowStep T z (l,true)=z ↔ T z.2.1 l=none := by
  classical
  rcases z with ⟨x,i,F⟩
  constructor
  · intro h
    cases e : T i l with
    | none => rfl
    | some pair =>
      rcases pair with ⟨d,j⟩
      have p := congrArg Prod.fst h
      have q := congrArg (fun v : G×I×Marks G I => v.2.1) h
      have sameCell : d=0 := by
        have xx : x+d=x+0 := by simpa [retryRowStep,tick,localTick,e] using p
        exact add_left_cancel xx
      have sameType : j=i := by simpa [retryRowStep,tick,localTick,e] using q
      exact (noLoop i l (by simpa [sameCell,sameType] using e)).elim
  · intro h
    simp [retryRowStep,tick,localTick,h]

private theorem retryFalse_hold {G I L : Type*} [AddCommGroup G] (T : Table G I L)
    (z : G×I×Marks G I) (l : L) (unused : T z.2.1 l=none) :
    retryRowStep T z (l,false)=z := by
  rcases z with ⟨x,i,F⟩
  simp [retryRowStep,tick,localTick,unused]

private noncomputable def retryBitSlices {L : Type*} (U V : Set L) : Set (L×Bool) :=
  (U ×ˢ ({true} : Set Bool)) ∪ (V ×ˢ ({false} : Set Bool))

private theorem retryBitSlices_mass {L : Type*} [Finite L] [MeasurableSpace L] [MeasurableSingletonClass L]
    (μ : Measure L) [IsProbabilityMeasure μ] (A B : Set L)
    (a : ℝ≥0∞) (ha : a≤1) :
    (μ.prod (PMF.bernoulli a ha).toMeasure).real (retryBitSlices A B) =
      a.toReal*μ.real A+(1-a.toReal)*μ.real B := by
  let ν := (PMF.bernoulli a ha).toMeasure
  have disj : Disjoint (A ×ˢ ({true} : Set Bool)) (B ×ˢ ({false} : Set Bool)) := by
    apply Set.disjoint_left.2
    intro x hx hy
    have ht : x.2=true := hx.2
    have hf : x.2=false := hy.2
    simp [ht] at hf
  unfold retryBitSlices
  rw [measureReal_union disj ((Set.to_countable B).measurableSet.prod (measurableSet_singleton _))]
  simp only [Measure.real,Measure.prod_prod,ENNReal.toReal_mul,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),PMF.bernoulli_apply,
    Bool.cond_true,Bool.cond_false,ENNReal.toReal_sub_of_le ha ENNReal.one_ne_top,ENNReal.toReal_one]
  ring

set_option maxHeartbeats 900000 in
/-- For an admissible step, restricting to unused labels or true coins
costs at most a factor a in probability. On a hold this uses the unused
half of the labels, exactly as in the lazy proposal construction. -/
theorem retryRowSafeMass {G I L : Type*} [AddCommGroup G] [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (T : Table G I L)
    (noLoop : ∀ i l, T i l≠some (0,i)) (a : ℝ≥0∞) (ha : a≤1)
    (holdHalf : ∀ i, (1/2:ℝ)≤((PMF.uniformOfFintype L).toMeasure).real {l | T i l=none})
    (z y : G×I×Marks G I) :
    a.toReal*(tickLaw I L a ha).real {r | tick T r z=y} ≤
      (tickLaw I L a ha).real {r | tick T r z=y ∧ RestartSafe T z.2.1 r} := by
  classical
  let P := (PMF.uniformOfFintype L).toMeasure
  let Q := P.prod (PMF.bernoulli a ha).toMeasure
  let i := z.2.1
  let U := {l | T i l=none}
  let X := {l | retryRowStep T z (l,true)=y}
  let Y := {l | retryRowStep T z (l,false)=y}
  let b := a.toReal
  have p0 : 0≤b := ENNReal.toReal_nonneg
  have p1 : b≤1 := by
    dsimp only [b]
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top ha
  have measure_select (E : Set (L×Bool)) :
      (tickLaw I L a ha).real ((fun r => r i) ⁻¹' E)=Q.real E := by
    have pres : MeasurePreserving (fun r : Rows I L => r i) (tickLaw I L a ha) Q :=
      coordinateLaw Q i
    rw [Measure.real,Measure.real,← pres.map_eq,Measure.map_apply pres.measurable (Set.to_countable _).measurableSet]
  have base : {r | tick T r z=y}=(fun r => r i) ⁻¹' retryBitSlices X Y := by
    ext r
    change (tick T r z=y) ↔ r i∈retryBitSlices X Y
    rw [← retryRow_eval T z r]
    rcases h : r i with ⟨l,coin⟩
    cases coin <;> simp [retryBitSlices,X,Y,h]
  have safe : {r | tick T r z=y ∧ RestartSafe T z.2.1 r}=
      (fun r => r i) ⁻¹' retryBitSlices X (Y∩U) := by
    ext r
    change (tick T r z=y ∧ RestartSafe T z.2.1 r) ↔ r i∈retryBitSlices X (Y∩U)
    rw [← retryRow_eval T z r]
    change (retryRowStep T z (r i)=y ∧ RestartSafe T i r) ↔ _
    unfold RestartSafe
    rcases h : r i with ⟨l,coin⟩
    cases coin <;> simp [retryBitSlices,X,Y,U,h]
  rw [base,safe,measure_select,measure_select,retryBitSlices_mass,retryBitSlices_mass]
  change b*(b*P.real X+(1-b)*P.real Y)≤b*P.real X+(1-b)*P.real (Y∩U)
  by_cases hold : y=z
  · have xeq : X=U := by
      ext l
      change retryRowStep T z (l,true)=y ↔ T i l=none
      rw [hold]
      exact retryTrue_hold T noLoop z l
    have sub : U⊆Y := fun l h => (retryFalse_hold T z l h).trans hold.symm
    rw [xeq,inter_eq_right.mpr sub]
    have uHalf : (1/2:ℝ)≤P.real U := holdHalf i
    have ym : P.real Y≤1 := measureReal_le_one
    have non := mul_nonneg (sub_nonneg.mpr p1) (sub_nonneg.mpr ym)
    have aux := mul_nonneg p0 non
    have aux' := mul_nonneg (sub_nonneg.mpr p1) (mul_nonneg (sub_nonneg.mpr p1) (le_trans (by norm_num) uHalf))
    have h := mul_nonneg (mul_nonneg p0 (sub_nonneg.mpr p1)) (show 0≤2*P.real U-1 by linarith)
    nlinarith only [aux,aux',h]
  · have sub : Y⊆X := by
      intro l h
      rcases retryFalse_step T z l with stop | move
      · exact (hold (h.symm.trans stop)).elim
      · exact move.symm.trans h
    have le := measureReal_mono (μ := P) sub
    have no : 0≤1-b := sub_nonneg.mpr p1
    have safePos : 0≤(1-b)*P.real (Y∩U) := mul_nonneg no ENNReal.toReal_nonneg
    have one := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left le no) p0
    nlinarith only [one,safePos]


/-- The mark update is reconstructible from the next full vertex on a
simple graph. An unchanged vertex signifies a hold. -/
private noncomputable def retryAdvance {G I : Type*} [AddCommGroup G]
    (z : G×I×Marks G I) (v : G×I) : G×I×Marks G I := by
  classical
  exact if v=(z.1,z.2.1) then z else
    let d := v.1-z.1
    let e : Sym2 (G×I) := s((0,z.2.1),(d,v.2))
    (v.1,v.2,(insert e z.2.2).image (Sym2.map (fun q => (q.1-d,q.2))))

private theorem retryTick_fromVertex {G I L : Type*} [AddCommGroup G]
    (T : Table G I L) (noLoop : ∀ i l, T i l≠some (0,i))
    (z : G×I×Marks G I) (r : Rows I L) :
    tick T r z=retryAdvance z ((tick T r z).1,(tick T r z).2.1) := by
  classical
  rcases z with ⟨x,i,F⟩
  cases label : T i (r i).1 with
  | none => simp [tick,localTick,label,retryAdvance]
  | some pair =>
    rcases pair with ⟨d,j⟩
    have diff : (x+d,j)≠(x,i) := by
      intro h
      have xx : x+d=x+0 := by simpa using congrArg Prod.fst h
      have cell : d=0 := add_left_cancel xx
      have typ : j=i := congrArg Prod.snd h
      exact noLoop i (r i).1 (by simpa [cell,typ] using label)
    by_cases accepted : s((0,i),(d,j))∈F ∨ (r i).2=true
    · simp [tick,localTick,label,accepted,retryAdvance,diff]
    · simp [tick,localTick,label,accepted,retryAdvance]

noncomputable def retryVertexPath {G I L : Type*} [AddCommGroup G] (T : Table G I L)
    (i : I) {m : ℕ} (w : Fin m → Rows I L) (t : Fin (m+1)) : G×I :=
  ((retryReference T i w t).1,(retryReference T i w t).2.1)

theorem retryVerticesDetermine {G I L : Type*} [AddCommGroup G]
    (T : Table G I L) (noLoop : ∀ i l, T i l≠some (0,i)) (i : I)
    {m : ℕ} (w u : Fin m → Rows I L) :
    retryVertexPath T i w=retryVertexPath T i u ↔
      ∀ t≤m, retryReference T i w t=retryReference T i u t := by
  constructor
  · intro e t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      let j : Fin m := ⟨t,by omega⟩
      let k : Fin (m+1) := ⟨t+1,by omega⟩
      have v := congrFun e k
      change ((retryReference T i w (t+1)).1,(retryReference T i w (t+1)).2.1)=
        ((retryReference T i u (t+1)).1,(retryReference T i u (t+1)).2.1) at v
      have ew : retryReference T i w (t+1)=tick T (w j) (retryReference T i w t) :=
        retryReference_succ T i w j
      have eu : retryReference T i u (t+1)=tick T (u j) (retryReference T i u t) :=
        retryReference_succ T i u j
      rw [ew,eu] at v ⊢
      rw [retryTick_fromVertex T noLoop, retryTick_fromVertex T noLoop (retryReference T i u t),v,ih (by omega)]
  · intro e
    funext t
    unfold retryVertexPath
    rw [e t (Nat.lt_succ_iff.mp t.isLt)]

noncomputable def retryOldVisits {G I L : Type*} [AddCommGroup G]
    (T : Table G I L) (i : I) (A : Set G) {m : ℕ} (w : Fin m → Rows I L) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j : Fin m => (retryReference T i w j).1∈A)).card

def retrySafeEvent {G I L : Type*} [AddCommGroup G] (T : Table G I L)
    (i : I) (A : Set G) (m : ℕ) : Set (Fin m → Rows I L) :=
  {w | ∀ j : Fin m, (retryReference T i w j).1∈A → RestartSafe T (retryReference T i w j).2.1 (w j)}

/-- For every reference vertex history, the prescribed rows have
probability at least a to the power of its visits to the old trace,
relative to the mass of that history. -/
theorem retrySafeOnPath {G I L : Type*} [AddCommGroup G] [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (T : Table G I L)
    (noLoop : ∀ i l, T i l≠some (0,i)) (a : ℝ≥0∞) (ha : a≤1)
    (holdHalf : ∀ i, (1/2:ℝ)≤((PMF.uniformOfFintype L).toMeasure).real {l | T i l=none})
    (i : I) (A : Set G) (m : ℕ) (u : Fin m → Rows I L) :
    let μ := words (tickLaw I L a ha) m
    let E := {w | retryVertexPath T i w=retryVertexPath T i u}
    a.toReal^(retryOldVisits T i A u)*μ.real E≤μ.real (E∩retrySafeEvent T i A m) := by
  classical
  intro μ E
  let z := retryReference T i u
  let ν := tickLaw I L a ha
  let D := fun j : Fin m => {r | tick T r (z j)=z (j.val+1)}
  let S := fun j : Fin m => {r | tick T r (z j)=z (j.val+1) ∧
    ((z j).1∈A → RestartSafe T (z j).2.1 r)}
  have rectangle : E=Set.pi univ D := by
    ext w
    change (retryVertexPath T i w=retryVertexPath T i u) ↔ w∈Set.pi univ D
    rw [retryVerticesDetermine T noLoop i w u, retryPathRectangle T i w z (by rfl)]
    simp [D,Set.mem_univ_pi]
  have safeRect : E∩retrySafeEvent T i A m=Set.pi univ S := by
    ext w
    constructor
    · intro h
      have path := (retryVerticesDetermine T noLoop i w u).mp h.1
      have rows := (retryPathRectangle T i w z (by rfl)).mp path
      apply Set.mem_univ_pi.mpr
      intro j
      refine ⟨rows j,?_⟩
      have e : retryReference T i w j=z j := path j j.isLt.le
      have f := h.2 j
      rwa [e] at f
    · intro h
      have rows (j : Fin m) : w j∈S j := Set.mem_univ_pi.mp h j
      have path := (retryPathRectangle T i w z (by rfl)).mpr (fun j => (rows j).1)
      refine ⟨(retryVerticesDetermine T noLoop i w u).mpr path,?_⟩
      intro j old
      rw [path j j.isLt.le] at old ⊢
      exact (rows j).2 old
  have mass (B : Fin m → Set (Rows I L)) :
      μ.real (Set.pi univ B)=∏ j, ν.real (B j) := by
    simp only [μ,words,Measure.real,Measure.pi_pi,ENNReal.toReal_prod,ν]
  rw [safeRect,rectangle,mass,mass]
  let factor := fun j : Fin m => if (z j).1∈A then a.toReal else 1
  have count : (∏ j, factor j)=a.toReal^retryOldVisits T i A u := by
    dsimp only [factor,retryOldVisits,z]
    rw [← Finset.prod_filter,Finset.prod_const]
  rw [← count,← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro j _
    exact mul_nonneg (by simp [factor]; positivity) ENNReal.toReal_nonneg
  · intro j _
    by_cases old : (z j).1∈A
    · simpa [factor,old,D,S,ν] using retryRowSafeMass T noLoop a ha holdHalf (z j) (z (j.val+1))
    · simp [factor,old,D,S]


/-- Integrate a lower probability bound given on each atom of a finite
observed history. The chosen reference event is a union of such atoms. -/
private theorem retryIntegrateFibers {Ω H : Type*} [Finite Ω] [Fintype H]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (history : Ω → H) (E good : Set Ω) (f : H → ℝ)
    (known : ∀ u v, history u=history v → (u∈E ↔ v∈E))
    (lower : ∀ h, f h*μ.real (history ⁻¹' {h})≤μ.real ((history ⁻¹' {h})∩good)) :
    (∫ w in E, f (history w) ∂μ)≤μ.real (E∩good) := by
  classical
  let B := fun h => history ⁻¹' {h}
  have part (w : Ω) : f (history w)=∑ h, (B h).indicator (fun _ => f h) w := by
    symm
    rw [Finset.sum_eq_single (history w)]
    · simp [B]
    · intro h _ ne
      have no : w∉B h := fun eq => ne (show history w=h from eq).symm
      exact indicator_of_not_mem no _
    · simp
  conv_lhs => arg 2; ext w; rw [part w]
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  have split : (∑ h, μ.real (B h∩(E∩good)))=μ.real (E∩good) := by
    have h := sum_measureReal_preimage_singleton (μ := μ.restrict (E∩good)) (f := history) Finset.univ
      (fun _ _ => (Set.to_countable _).measurableSet)
    simp only [B,measureReal_restrict_apply (Set.to_countable _).measurableSet,Finset.coe_univ,
      preimage_univ,measureReal_restrict_apply_univ,Set.univ_inter] at h
    exact h
  rw [← split]
  apply Finset.sum_le_sum
  intro h _
  rw [integral_indicator_const _ (Set.to_countable _).measurableSet,smul_eq_mul,
    measureReal_restrict_apply (Set.to_countable _).measurableSet,mul_comm]
  by_cases ex : ∃ w, w∈B h ∧ w∈E
  · obtain ⟨w,e,wE⟩ := ex
    have sub : B h⊆E := fun v hv => (known w v
      ((show history w=h from e).trans (show history v=h from hv).symm)).mp wE
    rw [← inter_assoc,inter_eq_left.mpr sub]
    exact lower h
  · have empty : B h∩E=∅ := by
      ext w
      simp only [mem_empty_iff_false,iff_false]
      exact fun hw => ex ⟨w,hw⟩
    rw [← inter_assoc,empty,empty_inter,measureReal_empty,mul_zero]

private theorem retryOldVisits_congr {G I L : Type*} [AddCommGroup G] (T : Table G I L)
    (i : I) (A : Set G) {m : ℕ} (w u : Fin m → Rows I L)
    (e : retryVertexPath T i w=retryVertexPath T i u) :
    retryOldVisits T i A w=retryOldVisits T i A u := by
  classical
  unfold retryOldVisits
  congr 1
  apply Finset.filter_congr
  intro j _
  have eq := congrArg Prod.fst (congrFun e (Fin.castSucc j))
  change (retryReference T i w j).1=(retryReference T i u j).1 at eq
  rw [eq]

/-- Integrate the safe-row estimate on any event determined by the
reference vertex path. -/
theorem retryIntegratedSafe {G I L : Type*} [AddCommGroup G] [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (T : Table G I L)
    (noLoop : ∀ i l, T i l≠some (0,i)) (a : ℝ≥0∞) (ha : a≤1)
    (holdHalf : ∀ i, (1/2:ℝ)≤((PMF.uniformOfFintype L).toMeasure).real {l | T i l=none})
    (i : I) (A : Set G) (m : ℕ) (E : Set (Fin m → Rows I L))
    (observed : ∀ w u, retryVertexPath T i w=retryVertexPath T i u → (w∈E ↔ u∈E)) :
    let μ := words (tickLaw I L a ha) m
    (∫ w in E, a.toReal^retryOldVisits T i A w ∂μ)≤μ.real (E∩retrySafeEvent T i A m) := by
  classical
  intro μ
  let Full := Set.range (retryVertexPath T i (m := m))
  letI : Fintype Full := (Set.finite_range _).fintype
  let H := fun w => (⟨retryVertexPath T i w,w,rfl⟩ : Full)
  let pick := fun h : Full => h.2.choose
  have rep (h : Full) : H (pick h)=h := Subtype.ext h.2.choose_spec
  let f := fun h : Full => a.toReal^retryOldVisits T i A (pick h)
  have fn (w) : f (H w)=a.toReal^retryOldVisits T i A w := by
    have e := congrArg Subtype.val (rep (H w))
    dsimp only [f]
    rw [retryOldVisits_congr T i A _ w e]
  simp_rw [← fn]
  apply retryIntegrateFibers μ H E (retrySafeEvent T i A m) f
  · exact fun w u e => observed w u (congrArg Subtype.val e)
  · intro h
    have eq : H ⁻¹' {h}={w | retryVertexPath T i w=retryVertexPath T i (pick h)} := by
      ext w
      change (H w=h) ↔ retryVertexPath T i w=retryVertexPath T i (pick h)
      have e : retryVertexPath T i (pick h)=h.val := congrArg Subtype.val (rep h)
      rw [e]
      exact Subtype.ext_iff
    rw [eq]
    exact retrySafeOnPath T noLoop a ha holdHalf i A m (pick h)


/-- Inverse-square potential of the translated trace at the restart. -/
noncomputable def retryPotential {d : ℕ} (A : Finset (Cell d)) : ℝ :=
  ∑ x ∈ A, (1+‖x‖)⁻¹ ^ 2

theorem retryPotential_nonneg {d : ℕ} (A : Finset (Cell d)) : 0≤retryPotential A :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- The Green estimate bounds the expected number of departure ticks at
old cells by the inverse-square potential of the trace. -/
theorem retryVisitsFromGreen {d : ℕ} {I L : Type*}
    [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]
    (T : Table (Cell d) I L) (i : I) (A : Finset (Cell d)) (m : ℕ)
    (a : ℝ≥0∞) (ha : a≤1) (C : ℝ)
    (green : ∀ x∈A, proposalGreenSum T i x m m a ha≤C/(1+‖x‖)^2) :
    (∫ w, (retryOldVisits T i (A:Set (Cell d)) w:ℝ) ∂words (tickLaw I L a ha) m)≤
      C*retryPotential A := by
  classical
  let μ := words (tickLaw I L a ha) m
  let pos' := fun (w : Fin m → Rows I L) (t : ℕ) => (retryReference T i w t).1
  let atom := fun x t => {w | pos' w t=x}
  have point (w) : (retryOldVisits T i (A:Set (Cell d)) w:ℝ)=
      ∑ x ∈ A, ∑ t : Fin m, (atom x t).indicator (fun _ => (1:ℝ)) w := by
    rw [Finset.sum_comm]
    unfold retryOldVisits
    rw [Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Nat.cast_one]
    change (if pos' w j∈(A:Set (Cell d)) then (1:ℝ) else 0)=_
    by_cases h : pos' w j∈(A:Set (Cell d))
    · rw [if_pos h,Finset.sum_eq_single (pos' w j)]
      · simp [atom]
      · intro x _ ne
        have absent : w∉atom x j := fun eq => ne (show pos' w j=x from eq).symm
        rw [indicator_of_not_mem absent]
      · exact fun no => (no h).elim
    · rw [if_neg h]
      symm
      apply Finset.sum_eq_zero
      intro x hx
      apply indicator_of_not_mem
      intro e
      exact h ((show pos' w j=x from e).symm ▸ hx)
  simp_rw [point]
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  have per (x) (hx : x∈A) :
      (∫ w, ∑ t : Fin m, (atom x t).indicator (fun _ => (1:ℝ)) w ∂μ)≤
        C*((1+‖x‖)⁻¹ ^ 2) := by
    rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
    simp only [integral_indicator_const (1:ℝ) (Set.to_countable _).measurableSet,smul_eq_mul,mul_one]
    rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => μ.real (atom x t)) m]
    have h := Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.range m) (t := Finset.range (m+1))
      (f := fun t => μ.real (atom x t)) (Finset.range_mono (Nat.le_succ _))
      (fun _ _ _ => ENNReal.toReal_nonneg)
    refine h.trans ((green x hx).trans_eq ?_)
    rw [div_eq_mul_inv,inv_pow]
  exact (Finset.sum_le_sum per).trans_eq (by rw [retryPotential,Finset.mul_sum])

/-- Jensen's bound for exp(-cX) restricted to an event of probability at
least p. The proof uses the tangent inequality for exp directly. -/
theorem retryExpFromMean {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Set Ω) (X : Ω → ℝ) (c U p : ℝ) (c0 : 0≤c) (U0 : 0≤U)
    (pp : 0<p) (ep : p≤μ.real E) (X0 : ∀ w, 0≤X w)
    (mean : (∫ w, X w ∂μ)≤U) :
    p*Real.exp (-(c*U/p))≤∫ w in E, Real.exp (-(c*X w)) ∂μ := by
  let ν := μ.restrict E
  let q := μ.real E
  let θ := c*U/q
  let K := Real.exp (-θ)
  have qp : 0<q := pp.trans_le ep
  have mE : MeasurableSet E := (Set.to_countable E).measurableSet
  have restricted : (∫ w, X w ∂ν)≤U := by
    have h : (∫ w in E, X w ∂μ)≤∫ w, X w ∂μ :=
      setIntegral_le_integral Integrable.of_finite (ae_of_all μ X0)
    exact h.trans mean
  have tangent (w) : K*(1-c*X w+θ)≤Real.exp (-(c*X w)) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-c*X w+θ)) (Real.exp_nonneg (-θ))
    have eq : Real.exp (-θ)*Real.exp (-c*X w+θ)=Real.exp (-(c*X w)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ = Real.exp (-θ)*(-c*X w+θ+1) := by dsimp [K]; ring
      _ ≤ Real.exp (-θ)*Real.exp (-c*X w+θ) := h
      _ = _ := eq
  have hI := integral_mono (μ := ν) Integrable.of_finite Integrable.of_finite tangent
  have m : ν.real univ=q := measureReal_restrict_apply_univ E
  have intConst (a : ℝ) : (∫ _ : Ω, a ∂ν)=q*a := by rw [integral_const,smul_eq_mul,m]
  have i1 : (∫ w : Ω, (1-c*X w+θ) ∂ν)=q - c*(∫ w, X w ∂ν)+q*θ := by
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_sub Integrable.of_finite Integrable.of_finite,integral_const_mul,intConst,intConst,mul_one]
  rw [integral_const_mul,i1] at hI
  have qt : q*θ=c*U := by
    dsimp only [θ]
    rw [mul_comm q,div_mul_cancel₀ _ qp.ne']
  rw [qt] at hI
  have low : q*K≤∫ w, Real.exp (-(c*X w)) ∂ν := by
    have cost := mul_le_mul_of_nonneg_left restricted c0
    have h := mul_le_mul_of_nonneg_left (show q≤q-c*(∫ w, X w ∂ν)+c*U by linarith only [cost])
      (show 0≤K from Real.exp_nonneg _)
    exact (mul_comm q K).le.trans (h.trans hI)
  have ratio := div_le_div_of_nonneg_left (mul_nonneg c0 U0) pp ep
  have tp : Real.exp (-(c*U/p))≤K := Real.exp_le_exp.mpr (neg_le_neg ratio)
  exact (mul_le_mul ep tp (Real.exp_nonneg _) qp.le).trans low

/-- The rate penalty can be bounded by 2(1-a) on the proposal clock. -/
theorem retryCoinExponent (a : ℝ) (half : 1/2≤a) (ha : a≤1) (j : ℕ) :
    Real.exp (-(2*(1-a)*(j:ℝ)))≤a^j := by
  have p : 0<a := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [Real.log_inv] at h
  have eq : a⁻¹-1=(1-a)/a := by field_simp
  rw [eq] at h
  have low : (1-a)/a≤2*(1-a) := by
    apply (div_le_iff₀ p).2
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (show 0≤2*a-1 by linarith)]
  have h' : Real.exp (-(2*(1-a)))≤a := by
    exact (Real.exp_le_exp.mpr (show -(2*(1-a))≤Real.log a by linarith only [h,low])).trans_eq
      (Real.exp_log p)
  have pow := pow_le_pow_left₀ (Real.exp_nonneg _) h' j
  rw [← Real.exp_nat_mul] at pow
  convert pow using 1
  congr 1
  ring


/-- The exact good rows force both initially marked paths to follow the
same fresh reference under the shared proposal array. -/
def retryJointAgreement {G I L : Type*} [AddCommGroup G] (T : Table G I L) (i : I)
    (H₁ H₂ : Marks G I) (m : ℕ) : Set (Fin m → Rows I L) :=
  {w | ∀ t≤m,
    let p := (List.ofFn w).take t
    let z := retryReference T i w t
    ((run T (0,i,H₁) p).1,(run T (0,i,H₁) p).2.1)=
      (z.1,z.2.1) ∧
    ((run T (0,i,H₂) p).1,(run T (0,i,H₂) p).2.1)=(z.1,z.2.1)}

theorem retrySafe_impliesAgreement {G I L : Type*} [AddCommGroup G]
    (T : Table G I L) (i : I) (A : Set G) (H₁ H₂ : Marks G I) (m : ℕ)
    (support₁ : MarkSupport A H₁) (support₂ : MarkSupport A H₂) :
    retrySafeEvent T i A m⊆retryJointAgreement T i H₁ H₂ m := by
  intro w safe t ht
  have h₁ := markedRestart_prefix T i H₁ A support₁ w safe t ht
  have h₂ := markedRestart_prefix T i H₂ A support₂ w safe t ht
  exact ⟨congrArg (fun p => (p.1,p.2.1)) h₁,congrArg (fun p => (p.1,p.2.1)) h₂⟩

/-- One attempt on the actual proposal clock. For an event of the fresh
vertex path of mass at least p, the joint event of that path outcome and
agreement has probability at least p exp(-2(1-a) C V(A)/p). -/
theorem retryOneAttempt {d : ℕ} {I L : Type*}
    [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]
    (T : Table (Cell d) I L) (noLoop : ∀ i l, T i l≠some (0,i))
    (a : ℝ≥0∞) (ha : a≤1) (weak : (1/2:ℝ)≤a.toReal)
    (holdHalf : ∀ i, (1/2:ℝ)≤((PMF.uniformOfFintype L).toMeasure).real {l | T i l=none})
    (i : I) (A : Finset (Cell d)) (H₁ H₂ : Marks (Cell d) I)
    (support₁ : MarkSupport (A:Set (Cell d)) H₁) (support₂ : MarkSupport (A:Set (Cell d)) H₂)
    (m : ℕ) (C p : ℝ) (C0 : 0≤C) (pp : 0<p)
    (green : ∀ x∈A, proposalGreenSum T i x m m a ha≤C/(1+‖x‖)^2)
    (E : Set (Fin m → Rows I L))
    (observed : ∀ w u, retryVertexPath T i w=retryVertexPath T i u → (w∈E ↔ u∈E)) :
    let μ := words (tickLaw I L a ha) m
    p≤μ.real E →
    p*Real.exp (-(2*(1-a.toReal)*C*retryPotential A/p))≤
      μ.real (E∩retryJointAgreement T i H₁ H₂ m) := by
  intro μ pe
  let visits := fun (w : Fin m → Rows I L) => (retryOldVisits T i (A:Set (Cell d)) w:ℝ)
  let c := 2*(1-a.toReal)
  let U := C*retryPotential A
  have hi : a.toReal≤1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top ha
  have c0 : 0≤c := by dsimp [c]; linarith
  have U0 : 0≤U := mul_nonneg C0 (retryPotential_nonneg A)
  have mean := retryVisitsFromGreen T i A m a ha C green
  have jensen := retryExpFromMean μ E visits c U p c0 U0 pp pe
    (fun _ => Nat.cast_nonneg _) mean
  have bound : (∫ w in E, Real.exp (-(c*visits w)) ∂μ)≤
      ∫ w in E, a.toReal^retryOldVisits T i (A:Set (Cell d)) w ∂μ :=
    integral_mono Integrable.of_finite Integrable.of_finite
      (fun w => retryCoinExponent a.toReal weak hi (retryOldVisits T i (A:Set (Cell d)) w))
  have mass := retryIntegratedSafe T noLoop a ha holdHalf i (A:Set (Cell d)) m E observed
  have agree := measureReal_mono (μ := μ)
    (show E∩retrySafeEvent T i (A:Set (Cell d)) m⊆E∩retryJointAgreement T i H₁ H₂ m from
      fun _ h => ⟨h.1,retrySafe_impliesAgreement T i _ H₁ H₂ m support₁ support₂ h.2⟩)
  have e : c*U=2*(1-a.toReal)*C*retryPotential A := by dsimp [c,U]; ring
  rw [← e]
  exact jensen.trans (bound.trans (mass.trans agree))

/-- The one-attempt statement under the actual proposal-prefix conditional
law. The restart data may be chosen from that observed history. -/
theorem retryOneAttemptAtStop {d : ℕ} {I L : Type*}
    [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]
    (T : Table (Cell d) I L) (noLoop : ∀ i l, T i l≠some (0,i))
    (a : ℝ≥0∞) (ha : a≤1) (weak : (1/2:ℝ)≤a.toReal)
    (holdHalf : ∀ i, (1/2:ℝ)≤((PMF.uniformOfFintype L).toMeasure).real {l | T i l=none})
    (i : I) (A : Finset (Cell d)) (H₁ H₂ : Marks (Cell d) I)
    (support₁ : MarkSupport (A:Set (Cell d)) H₁) (support₂ : MarkSupport (A:Set (Cell d)) H₂)
    (m M : ℕ) (τ : (Fin M → Rows I L) → ℕ) (stop : ProposalStoppingRule τ)
    (w₀ : Fin M → Rows I L) (fit : τ w₀+m≤M) (C p : ℝ) (C0 : 0≤C) (pp : 0<p)
    (green : ∀ x∈A, proposalGreenSum T i x m m a ha≤C/(1+‖x‖)^2)
    (E : Set (Fin m → Rows I L))
    (observed : ∀ w u, retryVertexPath T i w=retryVertexPath T i u → (w∈E ↔ u∈E)) :
    let ν := tickLaw I L a ha
    let P := words ν M
    let past := stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w₀}
    let Q := ProbabilityTheory.cond P past
    P past≠0 → p≤(words ν m).real E →
    p*Real.exp (-(2*(1-a.toReal)*C*retryPotential A/p))≤
      Q.real (proposalSuffix (τ w₀) m fit ⁻¹' (E∩retryJointAgreement T i H₁ H₂ m)) := by
  intro ν P past Q mass pe
  have law := stoppedSuffixLaw ν τ stop w₀ fit mass
  rw [Measure.real,law.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet]
  exact retryOneAttempt T noLoop a ha weak holdHalf i A H₁ H₂ support₁ support₂ m C p C0 pp green E observed pe


/-- After the first failed attempt, search again at the first eligible
time at or after its observed failure. The sentinel is the killing tick. -/
noncomputable def retryFailureTick (failure : ℕ → ℕ → Prop) (kill start : ℕ) : ℕ :=
  firstRecordTick (fun t => start<t ∧ failure start t) kill

noncomputable def retryStartTick (ready : ℕ → Prop) (failure : ℕ → ℕ → Prop) (kill : ℕ) : ℕ → ℕ
  | 0 => firstRecordTick ready kill
  | j+1 => firstRecordTick
    (fun t => retryFailureTick failure kill (retryStartTick ready failure kill j)≤t ∧ ready t) kill

theorem retryStart_bounded (ready : ℕ → Prop) (failure : ℕ → ℕ → Prop) (kill j : ℕ) :
    retryStartTick ready failure kill j≤kill := by
  cases j <;> exact (firstRecordTick_spec _ _).1

theorem retryFailure_bounded (failure : ℕ → ℕ → Prop) (kill start : ℕ) :
    retryFailureTick failure kill start≤kill := (firstRecordTick_spec _ _).1

theorem retryFailure_start_le (failure : ℕ → ℕ → Prop) (kill start : ℕ) (bound : start≤kill) :
    start≤retryFailureTick failure kill start := by
  rcases lt_or_eq_of_le (retryFailure_bounded failure kill start) with live | dead
  · exact ((firstRecordTick_spec _ _).2.2 live).1.le
  · rwa [dead]

theorem retryStart_failure_le (ready : ℕ → Prop) (failure : ℕ → ℕ → Prop) (kill j : ℕ) :
    retryFailureTick failure kill (retryStartTick ready failure kill j)≤
      retryStartTick ready failure kill (j+1) := by
  rcases lt_or_eq_of_le (retryStart_bounded ready failure kill (j+1)) with live | dead
  · exact ((firstRecordTick_spec _ _).2.2 live).1
  · rw [dead]
    exact retryFailure_bounded _ _ _

/-- If changing unread rows preserves the predicates tested at each tick,
all retry starts and all first failure times are proposal stopping times. -/
theorem retryClockRules {A : Type*} {M : ℕ}
    (ready : (Fin M → A) → ℕ → Prop) (failure : (Fin M → A) → ℕ → ℕ → Prop)
    (kill : (Fin M → A) → ℕ) (kStop : ProposalStoppingRule kill)
    (readyKnown : ∀ t w v, (∀ i : Fin M, i.val<t → w i=v i) → (ready w t ↔ ready v t))
    (failKnown : ∀ s t w v, (∀ i : Fin M, i.val<t → w i=v i) →
      (failure w s t ↔ failure v s t))
    (j : ℕ) :
    ProposalStoppingRule (fun w => retryStartTick (ready w) (failure w) (kill w) j) ∧
    ProposalStoppingRule (fun w => retryFailureTick (failure w) (kill w)
      (retryStartTick (ready w) (failure w) (kill w) j)) := by
  have failRule (s : (Fin M → A) → ℕ) (sStop : ProposalStoppingRule s) :
      ProposalStoppingRule (fun w => retryFailureTick (failure w) (kill w) (s w)) := by
    apply firstRecordTick_stop _ kill kStop
    intro t w v past
    have one (u v : Fin M → A) (same : ∀ i : Fin M, i.val<t → u i=v i) :
        s u<t ∧ failure u (s u) t → s v<t ∧ failure v (s v) t := by
      rintro ⟨lt,fail⟩
      have eq := sStop u v (fun i hi => same i (hi.trans lt))
      exact ⟨eq ▸ lt,eq ▸ (failKnown (s u) t u v same).mp fail⟩
    exact ⟨one w v past,one v w (fun i hi => (past i hi).symm)⟩
  induction j with
  | zero =>
    let base : (Fin M → A) → ℕ := fun w => firstRecordTick (ready w) (kill w)
    have st : ProposalStoppingRule base := firstRecordTick_stop ready kill kStop readyKnown
    exact ⟨st,failRule base st⟩
  | succ j ih =>
    let prev := fun w => retryFailureTick (failure w) (kill w)
      (retryStartTick (ready w) (failure w) (kill w) j)
    let next := fun w => firstRecordTick (fun t => prev w≤t ∧ ready w t) (kill w)
    have st : ProposalStoppingRule next := by
      apply firstRecordTick_stop _ kill kStop
      intro t w v past
      have one (u v : Fin M → A) (same : ∀ i : Fin M, i.val<t → u i=v i) :
          prev u≤t ∧ ready u t → prev v≤t ∧ ready v t := by
        rintro ⟨le,reg⟩
        have eq : prev v=prev u := ih.2 u v (fun i hi => same i (hi.trans_le le))
        exact ⟨eq.symm ▸ le,(readyKnown t u v same).mp reg⟩
      exact ⟨one w v past,one v w (fun i hi => (past i hi).symm)⟩
    exact ⟨st,failRule next st⟩

/-- Geometric failure bound on the original proposal law. The estimate at
each live start is conditional on the observed prefix only. No good-window
event is included in that conditioning. -/
theorem retryAllFail {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {M : ℕ} (μ : Measure (Fin M → A)) [IsProbabilityMeasure μ]
    (ready : (Fin M → A) → ℕ → Prop) (failure : (Fin M → A) → ℕ → ℕ → Prop)
    (kill : (Fin M → A) → ℕ) (kStop : ProposalStoppingRule kill) (killBound : ∀ w, kill w≤M)
    (readyKnown : ∀ t w v, (∀ i : Fin M, i.val<t → w i=v i) → (ready w t ↔ ready v t))
    (failKnown : ∀ s t w v, (∀ i : Fin M, i.val<t → w i=v i) →
      (failure w s t ↔ failure v s t))
    (q : ℝ) (q0 : 0≤q) (N : ℕ)
    (trial : ∀ j≤N, ∀ w,
      let τ := fun v => retryStartTick (ready v) (failure v) (kill v) j
      let H := stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w}
      τ w<kill w → μ H≠0 →
      (ProbabilityTheory.cond μ H)
        {v | retryFailureTick (failure v) (kill v) (τ v)<kill v}≤ENNReal.ofReal q) :
    μ.real {w | retryFailureTick (failure w) (kill w)
      (retryStartTick (ready w) (failure w) (kill w) N)<kill w}≤q^(N+1) := by
  classical
  let τ := fun j w => retryStartTick (ready w) (failure w) (kill w) j
  let ρ := fun j w => retryFailureTick (failure w) (kill w) (τ j w)
  let E := fun j => {w | τ j w<kill w}
  let F := fun j => {w | ρ j w<kill w}
  have stop (j) : ProposalStoppingRule (τ j) := (retryClockRules ready failure kill kStop readyKnown failKnown j).1
  have bound (j) (w) : τ j w≤M := (retryStart_bounded _ _ _ j).trans (killBound w)
  let H := fun j => finiteRecordHistory (τ j) (bound j)
  have mass j (hj : j≤N) : μ.real (F j)≤q*μ.real (E j) := by
    apply capHistoryBound μ (H j) (E j) (F j) q q0
    · intro w live
      exact (retryFailure_start_le _ _ _ (retryStart_bounded _ _ _ j)).trans_lt live
    · intro w v eq
      have te : τ j w=τ j v := congrArg (fun x => x.1.val) eq
      have rows := (finiteRecordHistory_eq (τ j) (bound j) (stop j) w v).mp eq.symm
      change (τ j w<kill w) ↔ (τ j v<kill v)
      rw [← te]
      constructor
      · intro alive
        by_contra! dead
        have same := kStop v w (fun a ha => rows a (ha.trans_le dead))
        omega
      · intro alive
        by_contra! dead
        have same := kStop w v (fun a ha => (rows a (ha.trans_le dead)).symm)
        omega
    · intro w live B pos
      have eq : B=stoppedProposalHistory (τ j) ⁻¹' {stoppedProposalHistory (τ j) w} :=
        finiteRecordHistory_atom (τ j) (bound j) (stop j) w (bound j w)
      rw [eq]
      exact trial j hj w live (eq ▸ pos)
  have pre j (hj : j≤N) : μ.real (E j)≤q^j := by
    induction j with
    | zero => simpa using (measureReal_le_one (μ := μ) (s := E 0))
    | succ j ih =>
      have sub : E (j+1)⊆F j := by
        intro w live
        exact (retryStart_failure_le (ready w) (failure w) (kill w) j).trans_lt live
      have a := (measureReal_mono (μ := μ) sub).trans (mass j (by omega))
      simpa only [pow_succ'] using a.trans (mul_le_mul_of_nonneg_left (ih (by omega)) q0)
  simpa only [pow_succ'] using (mass N le_rfl).trans (mul_le_mul_of_nonneg_left (pre N le_rfl) q0)


/-- Under two independent blocks, a lower probability bound on the
second block conditional on every successful first block multiplies the
probability of the first-block event. -/
theorem retryProductSuccess {A B : Type*} [Finite A] [Finite B] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    (P : Measure A) (Q : Measure B) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (ok : Set A) (success : A → Set B) (q : ℝ) (q0 : 0≤q)
    (lower : ∀ w∈ok, q≤Q.real (success w)) :
    q*P.real ok≤(P.prod Q).real {z | z.1∈ok ∧ z.2∈success z.1} := by
  let E := {z : A×B | z.1∈ok ∧ z.2∈success z.1}
  have mE : MeasurableSet E := (Set.to_countable E).measurableSet
  have mok : MeasurableSet ok := (Set.to_countable ok).measurableSet
  have h : (∫⁻ w, ok.indicator (fun _ => ENNReal.ofReal q) w ∂P) ≤ (P.prod Q) E := by
    rw [Measure.prod_apply mE]
    apply lintegral_mono
    intro w
    by_cases good : w∈ok
    · rw [indicator_of_mem good]
      have fiber : Prod.mk w ⁻¹' E=success w := by ext v; simp [E,good]
      change ENNReal.ofReal q≤Q (Prod.mk w ⁻¹' E)
      rw [fiber,← ENNReal.ofReal_toReal (measure_ne_top Q (success w))]
      exact ENNReal.ofReal_le_ofReal (lower w good)
    · rw [indicator_of_not_mem good]
      exact bot_le
  rw [lintegral_indicator mok,lintegral_const,Measure.restrict_apply_univ] at h
  have hr := ENNReal.toReal_mono (measure_ne_top _ _) h
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal q0] at hr

/-- Any forced synchronization block is followed by one common attempt
from the root type. The data of the fresh attempt can vary with the
observed block and is paid for by a uniform bound on its trace potential. -/
theorem retrySynchronizedTwoBlocks {d : ℕ} {I L F : Type*}
    [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {T : Table (Cell d) I L} (G : Geometry F T) (noLoop : ∀ i l, T i l≠some (0,i))
    (a : ℝ≥0∞) (ha : a≤1) (weak : 2⁻¹≤a)
    (holdHalf : ∀ i, (1/2:ℝ)≤((PMF.uniformOfFintype L).toMeasure).real {l | T i l=none})
    (s₁ s₂ : Cell d×I×Marks (Cell d) I) (h m : ℕ) (height : ∀ i, G.parent^[h] i=G.root)
    (A : (Fin h → Rows I L) → Finset (Cell d)) (C V : ℝ) (C0 : 0≤C)
    (green : ∀ x, proposalGreenSum T G.root x m m a ha≤C/(1+‖x‖)^2)
    (support : ∀ w, w∈Set.pi univ (fun _ : Fin h => forcingRows G.label) →
      MarkSupport (A w:Set (Cell d)) (run T s₁ (List.ofFn w)).2.2 ∧
      MarkSupport (A w:Set (Cell d)) (run T s₂ (List.ofFn w)).2.2 ∧ retryPotential (A w)≤V) :
    let ν := tickLaw I L a ha
    let B := Set.pi univ (fun _ : Fin h => forcingRows G.label)
    let c := ((((Fintype.card L : ℝ≥0∞)⁻¹*(2:ℝ≥0∞)⁻¹)^Fintype.card I)^h).toReal
    0<c ∧ c*Real.exp (-(2*(1-a.toReal)*C*V))≤
      ((words ν h).prod (words ν m)).real
        {z | z.1∈B ∧
          (run T s₁ (List.ofFn z.1)).2.1=G.root ∧ (run T s₂ (List.ofFn z.1)).2.1=G.root ∧
          z.2∈retryJointAgreement T G.root
            (run T s₁ (List.ofFn z.1)).2.2 (run T s₂ (List.ofFn z.1)).2.2 m} := by
  classical
  intro ν B c
  have low := forcingUniformLower G.label a ha weak h
  have finite : (((Fintype.card L : ℝ≥0∞)⁻¹*(2:ℝ≥0∞)⁻¹)^Fintype.card I)^h≠⊤ :=
    ne_top_of_le_ne_top (measure_ne_top (words ν h) B) low.2
  have cp : 0<c := ENNReal.toReal_pos low.1.ne' finite
  have cBound : c≤(words ν h).real B := ENNReal.toReal_mono (measure_ne_top _ _) low.2
  have weak' : (1/2:ℝ)≤a.toReal := by
    have h := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ha) weak
    simpa using h
  have a1 : a.toReal≤1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top ha
  let E := fun w : Fin h → Rows I L => {v : Fin m → Rows I L |
    (run T s₁ (List.ofFn w)).2.1=G.root ∧ (run T s₂ (List.ofFn w)).2.1=G.root ∧
    v∈retryJointAgreement T G.root (run T s₁ (List.ofFn w)).2.2 (run T s₂ (List.ofFn w)).2.2 m}
  refine ⟨cp,?_⟩
  rw [mul_comm c]
  apply (mul_le_mul_of_nonneg_left cBound (Real.exp_nonneg _)).trans
  apply retryProductSuccess (words ν h) (words ν m) B E _ (Real.exp_nonneg _)
  intro w good
  have force (r) (hr : r∈List.ofFn w) : ForcesParent T G.root G.parent r := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
    exact forcingRowsWork T G.root G.parent G.label G.hold G.parentEdge (w j)
      (Set.mem_univ_pi.mp good j)
  have u := forcedBlockType T G.root G.parent G.fixes s₁ (List.ofFn w) force
  have v := forcedBlockType T G.root G.parent G.fixes s₂ (List.ofFn w) force
  rw [List.length_ofFn,height] at u v
  obtain ⟨hs₁,hs₂,small⟩ := support w good
  have low := retryOneAttempt T noLoop a ha weak' holdHalf G.root (A w)
    (run T s₁ (List.ofFn w)).2.2 (run T s₂ (List.ofFn w)).2.2 hs₁ hs₂ m C 1 C0 zero_lt_one
    (fun x _ => green x) Set.univ (by simp) (by simp)
  have equal : E w=retryJointAgreement T G.root (run T s₁ (List.ofFn w)).2.2
      (run T s₂ (List.ofFn w)).2.2 m := by ext v'; simp [E,u,v]
  rw [equal]
  refine (Real.exp_le_exp.mpr ?_).trans (by simpa using low)
  have weight : 0≤2*(1-a.toReal)*C := mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr a1)) C0
  exact neg_le_neg (mul_le_mul_of_nonneg_left small weight)


/-- A synchronization block shifts the center by at most a bounded
distance. The same inverse-square potential changes by at most a fixed
factor under that shift. -/
theorem retryPotential_translate {d : ℕ} (A : Finset (Cell d)) (z : Cell d) :
    retryPotential (A.image (fun x => x-z))≤(1+‖z‖)^2*retryPotential A := by
  classical
  unfold retryPotential
  have same (x : Cell d) (_ : x∈A) (y : Cell d) (_ : y∈A) (e : x-z=y-z) : x=y := by
    exact add_right_cancel (show x+(-z)=y+(-z) from by simpa only [sub_eq_add_neg] using e)
  rw [Finset.sum_image same,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  have triangle := norm_add_le (x-z) z
  rw [sub_add_cancel] at triangle
  have bound : 1+‖x‖≤(1+‖z‖)*(1+‖x-z‖) := by
    nlinarith only [triangle,mul_nonneg (norm_nonneg z) (norm_nonneg (x-z))]
  have hp : 0<1+‖x‖ := by positivity
  have hq : 0<1+‖x-z‖ := by positivity
  have ratio : (1+‖x-z‖)⁻¹≤(1+‖z‖)*(1+‖x‖)⁻¹ := by
    rw [← one_div (1+‖x-z‖),← div_eq_mul_inv]
    apply (div_le_iff₀ hq).2
    rw [show (1+‖z‖)/(1+‖x‖)*(1+‖x-z‖)=
        ((1+‖z‖)*(1+‖x-z‖))/(1+‖x‖) by ring]
    exact (le_div_iff₀ hp).2 (by simpa using bound)
  exact (pow_le_pow_left₀ (by positivity) ratio 2).trans_eq (by rw [mul_pow])

/-- Two subsets occupying more than one window's worth of ticks have a
common usable tick. Applied to .65H and .70H this gives the search input. -/
theorem retryWindowsOverlap {α : Type*} [DecidableEq α] (W A B : Finset α)
    (a : A⊆W) (b : B⊆W)
    (aCount : (65/100:ℝ)*W.card≤A.card) (bCount : (70/100:ℝ)*W.card≤B.card)
    (hw : W.Nonempty) : (A∩B).Nonempty := by
  by_contra! empty
  have e : A∩B=∅ := Finset.not_nonempty_iff_eq_empty.mp empty
  have sum : (A∪B).card+(A∩B).card = A.card+B.card :=
    Finset.card_union_add_card_inter A B
  rw [e,Finset.card_empty,add_zero] at sum
  have s := Finset.card_le_card (Finset.union_subset a b)
  have real : (A.card:ℝ)+(B.card:ℝ)≤W.card := by exact_mod_cast (sum.symm ▸ s)
  have pos : (0:ℝ)<W.card := by exact_mod_cast Finset.card_pos.mpr hw
  linarith only [real,pos,aCount,bCount]

/-- The search for a usable tick costs at most a full window, including
when killing truncates the window. -/
theorem retrySearchLength (ready : ℕ → Prop) (kill begin span : ℕ)
    (windows : begin+span≤kill → ∃ t, begin≤t ∧ t<begin+span ∧ ready t) :
    firstRecordTick (fun t => begin≤t ∧ ready t) kill≤begin+span := by
  let t := firstRecordTick (fun t => begin≤t ∧ ready t) kill
  have spec := firstRecordTick_spec (fun t => begin≤t ∧ ready t) kill
  by_cases h : begin+span≤kill
  · obtain ⟨u,lo,hi,yes⟩ := windows h
    by_contra! late
    exact spec.2.1 u (hi.trans late) ⟨lo,yes⟩
  · exact spec.1.trans (le_of_not_ge h)

/-- The ceiling choices in Lemma 3.3 give its exact exponential failure
rate. This applies to the joint event with the window premise. -/
theorem retryFailureExponent (m : ℕ) (hm : 1≤m) :
    (1-(m:ℝ)^(-0.001:ℝ))^⌈(m:ℝ)^(0.003:ℝ)⌉₊≤Real.exp (-(m:ℝ)^(0.002:ℝ)) := by
  let x := (m:ℝ)
  let θ := x^(-0.001:ℝ)
  let N := ⌈x^(0.003:ℝ)⌉₊
  have x1 : 1≤x := by change (1:ℝ)≤(m:ℝ); exact_mod_cast hm
  have xp := zero_lt_one.trans_le x1
  have θ0 : 0≤θ := Real.rpow_nonneg xp.le _
  have θ1 : θ≤1 := by
    dsimp [θ]
    rw [Real.rpow_neg xp.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow x1 (by norm_num))
  have e : 1-θ≤Real.exp (-θ) := by linarith [Real.add_one_le_exp (-θ)]
  have h := pow_le_pow_left₀ (sub_nonneg.mpr θ1) e N
  rw [← Real.exp_nat_mul] at h
  have ce : x^(0.003:ℝ)≤N := Nat.le_ceil _
  have cross := mul_le_mul_of_nonneg_right ce θ0
  rw [show x^(0.003:ℝ)*θ=x^(0.002:ℝ) by
    dsimp [θ]
    rw [← Real.rpow_add xp]
    norm_num] at cross
  exact h.trans (Real.exp_le_exp.mpr (by linarith only [cross]))

theorem retryPolynomialFailure :
    ∀ᶠ m : ℕ in atTop, Real.exp (-(m:ℝ)^(0.002:ℝ))≤(m:ℝ)^(-450:ℝ) := by
  have h := (bernsteinTail 450 0.002 1 (by norm_num) (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),eventually_ge_atTop 1] with m rate hm
  have mp : (0:ℝ)<m := by exact_mod_cast hm
  rw [Real.rpow_neg mp.le]
  have k : 0<(m:ℝ)^(450:ℝ) := Real.rpow_pos_of_pos mp _
  rw [← one_div]
  apply (le_div_iff₀ k).2
  simp only [Function.comp_apply,neg_one_mul] at rate
  linarith only [rate]


/-- A fixed synchronization cost and the logarithmic potential penalty
give the polynomial lower bound used at retry starts. -/
theorem retryOneThousandth (c K ε : ℝ) (cp : 0<c)
    (small : K*ε≤0.0005) :
    ∀ᶠ m : ℕ in atTop, (m:ℝ)^(-0.001:ℝ)≤c*Real.exp (-(K*ε*Real.log m)) := by
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.0005)).comp tendsto_natCast_atTop_atTop
  filter_upwards [grows.eventually_ge_atTop c⁻¹,eventually_ge_atTop 1] with m large hm
  have mp : (0:ℝ)<m := by exact_mod_cast hm
  have m1 : (1:ℝ)≤m := by exact_mod_cast hm
  have weight : c⁻¹≤(m:ℝ)^(0.0005:ℝ) := large
  have factor : 1≤c*(m:ℝ)^(0.0005:ℝ) :=
    (inv_mul_cancel₀ cp.ne').symm.le.trans (by
      simpa only [mul_comm c] using mul_le_mul_of_nonneg_left weight cp.le)
  have p : 0≤(m:ℝ)^(-0.001:ℝ) := Real.rpow_nonneg mp.le _
  have pen : (m:ℝ)^(-0.0005:ℝ)≤Real.exp (-(K*ε*Real.log m)) := by
    rw [Real.rpow_def_of_pos mp]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right small (Real.log_nonneg m1)
    linarith only [h]
  calc
    _ ≤ (c*(m:ℝ)^(0.0005:ℝ))*(m:ℝ)^(-0.001:ℝ) := by
      simpa using mul_le_mul_of_nonneg_right factor p
    _ = c*(m:ℝ)^(-0.0005:ℝ) := by rw [mul_assoc,← Real.rpow_add mp]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left pen cp.le

theorem retryErrorBudget (J : ℝ) (J0 : 0≤J) (h : ℕ) :
    ∀ᶠ m : ℕ in atTop,
      2*J*((⌈(m:ℝ)^(0.035:ℝ)⌉₊:ℝ)+h+1)*(1+(⌈(m:ℝ)^(0.003:ℝ)⌉₊:ℝ))<
          (m:ℝ)^(0.05:ℝ) := by
  have big := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.012)).comp tendsto_natCast_atTop_atTop
  filter_upwards [big.eventually_gt_atTop (6*J*((h:ℝ)+3)),eventually_ge_atTop 1] with m large hm
  have mp : (0:ℝ)<m := by exact_mod_cast hm
  have m1 : (1:ℝ)≤m := by exact_mod_cast hm
  let x := (m:ℝ)^(0.035:ℝ)
  let y := (m:ℝ)^(0.003:ℝ)
  have x1 : 1≤x := Real.one_le_rpow m1 (by norm_num)
  have y1 : 1≤y := Real.one_le_rpow m1 (by norm_num)
  have ceilx := (Nat.ceil_lt_add_one (show 0≤x by linarith)).le
  have ceily := (Nat.ceil_lt_add_one (show 0≤y by linarith)).le
  have xBound : ((⌈x⌉₊:ℕ):ℝ)+h+1≤((h:ℝ)+3)*x := by
    nlinarith only [ceilx,x1,mul_nonneg (Nat.cast_nonneg h) (sub_nonneg.mpr x1)]
  have yBound : 1+((⌈y⌉₊:ℕ):ℝ)≤3*y := by linarith only [ceily,y1]
  have pow : 6*J*((h:ℝ)+3)<(m:ℝ)^(0.012:ℝ) := large
  calc
    _ ≤ (2*J*(((h:ℝ)+3)*x))*(3*y) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left xBound (by positivity)
      · exact yBound
      · positivity
      · positivity
    _ = (6*J*((h:ℝ)+3))*(x*y) := by ring
    _ < (m:ℝ)^(0.012:ℝ)*(x*y) :=
      mul_lt_mul_of_pos_right pow (mul_pos (zero_lt_one.trans_le x1) (zero_lt_one.trans_le y1))
    _ = _ := by dsimp [x,y]; rw [← Real.rpow_add mp,← Real.rpow_add mp]; norm_num

/-- Use the stopping-time trial estimates on the original law, then
restrict the error event to the window premise by an inclusion. -/
theorem retryJointWindowFailure {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {M : ℕ} (μ : Measure (Fin M → A)) [IsProbabilityMeasure μ]
    (ready : (Fin M → A) → ℕ → Prop) (failure : (Fin M → A) → ℕ → ℕ → Prop)
    (kill : (Fin M → A) → ℕ) (kStop : ProposalStoppingRule kill) (killBound : ∀ w, kill w≤M)
    (readyKnown : ∀ t w v, (∀ i : Fin M, i.val<t → w i=v i) → (ready w t ↔ ready v t))
    (failKnown : ∀ s t w v, (∀ i : Fin M, i.val<t → w i=v i) →
      (failure w s t ↔ failure v s t))
    (m : ℕ) (hm : 1≤m) (premise error : Set (Fin M → A)) :
    let n := ⌈(m:ℝ)^(0.003:ℝ)⌉₊
    let q := 1-(m:ℝ)^(-0.001:ℝ)
    (∀ j<n, ∀ w,
      let τ := fun v => retryStartTick (ready v) (failure v) (kill v) j
      let H := stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w}
      τ w<kill w → μ H≠0 →
      (ProbabilityTheory.cond μ H)
        {v | retryFailureTick (failure v) (kill v) (τ v)<kill v}≤ENNReal.ofReal q) →
    (premise∩error⊆{v | retryFailureTick (failure v) (kill v)
      (retryStartTick (ready v) (failure v) (kill v) (n-1))<kill v}) →
    μ.real (premise∩error)≤Real.exp (-(m:ℝ)^(0.002:ℝ)) := by
  intro n q trial sub
  have m1 : (1:ℝ)≤m := by exact_mod_cast hm
  have mp : (0:ℝ)<m := zero_lt_one.trans_le m1
  have np : 0<n := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos mp _)
  have eq : n-1+1=n := Nat.sub_add_cancel np
  have q0 : 0≤q := by
    unfold q
    rw [Real.rpow_neg mp.le]
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (Real.one_le_rpow m1 (by norm_num)))
  have bound := retryAllFail μ ready failure kill kStop killBound readyKnown failKnown q q0
    (n-1) (fun j hj => trial j (by omega))
  rw [eq] at bound
  exact ((measureReal_mono sub).trans bound).trans (retryFailureExponent m hm)


/-- Charge the search, forcing block and possible terminal disagreement.
The observable is constant on a live interval where no failure was observed. -/
theorem retryScheduleErrorOfAgreement {E : Type*} [SeminormedAddCommGroup E] (Z : ℕ → E)
    (ready : ℕ → Prop) (failure : ℕ → ℕ → Prop) (kill H h N : ℕ) (J : ℝ) (J0 : 0≤J)
    (windows : ∀ begin, begin+H≤kill → ∃ t, begin≤t ∧ t<begin+H ∧ ready t)
    (step : ∀ t<kill, ‖Z (t+1)-Z t‖≤2*J)
    (steady : ∀ a r, a+h<r → (∀ t, a<t → t≤r → ¬failure a t) → Z r=Z (a+h))
    (few : retryFailureTick failure kill (retryStartTick ready failure kill N)=kill) :
    ∀ t≤kill, ‖Z t-Z 0‖≤2*J*((H:ℝ)+h+1)*(N+1:ℝ) := by
  let s := retryStartTick ready failure kill
  let f := fun j => retryFailureTick failure kill (s j)
  let base : ℕ → ℕ | 0 => 0 | j+1 => f j
  let B := 2*J*((H:ℝ)+h+1)
  have jBound (j) : f j≤kill := retryFailure_bounded _ _ _
  have bv : 0≤B := by dsimp [B]; positivity
  have jOrder (j) : base j≤s j := by
    cases j with
    | zero => exact Nat.zero_le _
    | succ j => exact retryStart_failure_le ready failure kill j
  have startOrder (j) : s j≤f j := retryFailure_start_le _ _ _ (retryStart_bounded _ _ _ j)
  have wait (j) : s j≤base j+H := by
    have clock : s j=firstRecordTick (fun t => base j≤t ∧ ready t) kill := by
      cases j with
      | zero =>
        change firstRecordTick ready kill=firstRecordTick (fun t => 0≤t ∧ ready t) kill
        have e : (fun t : ℕ => 0≤t ∧ ready t)=ready := by funext t; simp
        rw [e]
      | succ _ => rfl
    rw [clock]
    exact retrySearchLength ready kill (base j) H (windows (base j))
  have travel (u t : ℕ) (lo : u≤t) (hi : t≤kill) :
      ‖Z t-Z u‖≤2*J*((t-u:ℕ):ℝ) := by
    induction t with
    | zero =>
      have same : u=0 := by omega
      simp [same]
    | succ t ih =>
      by_cases above : u≤t
      · have h := norm_add_le (Z (t+1)-Z t) (Z t-Z u)
        rw [sub_add_sub_cancel] at h
        refine h.trans ((add_le_add (step t (by omega)) (ih above (by omega))).trans_eq ?_)
        rw [show t+1-u=(t-u)+1 by omega,Nat.cast_add,Nat.cast_one]
        ring
      · have same : u=t+1 := by omega
        simp [same]
  have localBound (j t : ℕ) (lo : base j≤t) (hi : t≤f j) : ‖Z t-Z (base j)‖≤B := by
    let u := s j+h
    have uBound : u-base j≤H+h := by have q := wait j; dsimp [u]; omega
    by_cases short : t≤u
    · have bound : ((t-base j:ℕ):ℝ)≤((H:ℝ)+h+1) := by
        have h' : t-base j≤H+h+1 := by omega
        exact_mod_cast h'
      exact (travel _ _ lo (hi.trans (jBound j))).trans
        (mul_le_mul_of_nonneg_left bound (by positivity))
    · have long : u<t := lt_of_not_ge short
      have keep (r : ℕ) (ur : u≤r) (rf : r<f j) : Z r=Z u := by
        rcases lt_or_eq_of_le ur with lt | eq
        · apply steady (s j) r lt
          intro t st tr fail
          exact (firstRecordTick_spec (fun v => s j<v ∧ failure (s j) v) kill).2.1 t
            (tr.trans_lt rf) ⟨st,fail⟩
        · rw [eq]
      have uStart : base j≤u := (jOrder j).trans (Nat.le_add_right ..)
      have a := travel _ _ uStart (long.le.trans (hi.trans (jBound j)))
      have r : ((u-base j:ℕ):ℝ)≤(H:ℝ)+h := by exact_mod_cast uBound
      have extra : ‖Z t-Z u‖≤2*J := by
        rcases lt_or_eq_of_le hi with early | equal
        · rw [keep t long.le early,sub_self,norm_zero]
          positivity
        · have prev : u≤t-1 := by omega
          have before : t-1<f j := by omega
          have h' := step (t-1) (before.trans_le (jBound j))
          rw [Nat.sub_add_cancel (by omega : 1≤t),keep (t-1) prev before] at h'
          exact h'
      have triangle := norm_add_le (Z t-Z u) (Z u-Z (base j))
      rw [sub_add_sub_cancel] at triangle
      dsimp only [B]
      nlinarith only [triangle,extra,a,mul_le_mul_of_nonneg_left r (show 0≤2*J by positivity)]
  have all (j t : ℕ) (ht : t≤f j) : ‖Z t-Z 0‖≤B*(j+1:ℝ) := by
    induction j generalizing t with
    | zero =>
      have h' := localBound 0 t (Nat.zero_le _) ht
      simpa only [base,Nat.cast_zero,zero_add,mul_one] using h'
    | succ j ih =>
      by_cases old : t≤f j
      · have h := ih t old
        exact h.trans (mul_le_mul_of_nonneg_left (by push_cast; linarith) bv)
      · have lo : f j≤t := (lt_of_not_ge old).le
        have now := localBound (j+1) t lo ht
        have prev := ih (f j) le_rfl
        have h' := norm_add_le (Z t-Z (f j)) (Z (f j)-Z 0)
        rw [sub_add_sub_cancel] at h'
        have result := h'.trans (add_le_add now prev)
        push_cast
        linarith only [result]
  intro t ht
  exact all N t (ht.trans_eq few.symm)

/-- Positions stay at constant separation after the synchronization
block until a disagreement is observed. A final tick which is both
killing and disagreement is charged to the last attempt. -/
theorem retryScheduleError {d : ℕ} (Z : ℕ → Cell d)
    (ready : ℕ → Prop) (failure : ℕ → ℕ → Prop) (kill H h N : ℕ) (J : ℝ) (J0 : 0≤J)
    (windows : ∀ begin, begin+H≤kill → ∃ t, begin≤t ∧ t<begin+H ∧ ready t)
    (step : ∀ t<kill, ‖Z (t+1)-Z t‖≤2*J)
    (report : ∀ a t, a+h<t → Z t≠Z (a+h) → failure a t)
    (few : retryFailureTick failure kill (retryStartTick ready failure kill N)=kill) :
    ∀ t≤kill, ‖Z t-Z 0‖≤2*J*((H:ℝ)+h+1)*(N+1:ℝ) := by
  apply retryScheduleErrorOfAgreement Z ready failure kill H h N J J0 windows step _ few
  intro a r ar quiet
  by_contra diff
  exact quiet r (by omega) le_rfl (report a r ar diff)

set_option maxHeartbeats 1000000 in
/-- The stopped proposal-clock conclusion of Lemma 3.3, conditional on
the live-start probability bound and on usable windows. The error event
is intersected with the window premise after the retry calculation. -/
theorem retryStoppedError {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {M d : ℕ}
    (μ : Measure (Fin M → A)) [IsProbabilityMeasure μ]
    (Z : (Fin M → A) → ℕ → Cell d)
    (ready : (Fin M → A) → ℕ → Prop) (failure : (Fin M → A) → ℕ → ℕ → Prop)
    (kill : (Fin M → A) → ℕ) (kStop : ProposalStoppingRule kill) (killBound : ∀ w, kill w≤M)
    (readyKnown : ∀ t w v, (∀ i : Fin M, i.val<t → w i=v i) → (ready w t ↔ ready v t))
    (failKnown : ∀ s t w v, (∀ i : Fin M, i.val<t → w i=v i) →
      (failure w s t ↔ failure v s t))
    (J : ℝ) (J0 : 0≤J) (L₀ : ℕ) (premise : Set (Fin M → A))
    (same : ∀ w, Z w 0=0)
    (step : ∀ w t, t<kill w → ‖Z w (t+1)-Z w t‖≤2*J)
    (report : ∀ w a t, a+L₀<t → Z w t≠Z w (a+L₀) → failure w a t) :
    ∀ᶠ m : ℕ in atTop,
      let H := ⌈(m:ℝ)^(0.035:ℝ)⌉₊
      let n := ⌈(m:ℝ)^(0.003:ℝ)⌉₊
      let q := 1-(m:ℝ)^(-0.001:ℝ)
      (∀ w∈premise, ∀ begin, begin+H≤kill w → ∃ t, begin≤t ∧ t<begin+H ∧ ready w t) →
      (∀ j<n, ∀ w,
        let τ := fun v => retryStartTick (ready v) (failure v) (kill v) j
        let H' := stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w}
        τ w<kill w → μ H'≠0 →
        (ProbabilityTheory.cond μ H')
          {v | retryFailureTick (failure v) (kill v) (τ v)<kill v}≤ENNReal.ofReal q) →
      μ.real (premise∩{w | ∃ t≤kill w, (m:ℝ)^(0.05:ℝ)<‖Z w t‖})≤(m:ℝ)^(-450:ℝ) := by
  filter_upwards [retryErrorBudget J J0 L₀,retryPolynomialFailure,eventually_ge_atTop 1] with m budget tail hm
  intro H n q windows trial
  let error := {w | ∃ t≤kill w, (m:ℝ)^(0.05:ℝ)<‖Z w t‖}
  have sub : premise∩error⊆{v | retryFailureTick (failure v) (kill v)
      (retryStartTick (ready v) (failure v) (kill v) (n-1))<kill v} := by
    intro w hw
    by_contra absent
    have no : kill w≤retryFailureTick (failure w) (kill w)
        (retryStartTick (ready w) (failure w) (kill w) (n-1)) := le_of_not_gt absent
    have few := le_antisymm (retryFailure_bounded (failure w) (kill w) _) no
    obtain ⟨t,ht,h⟩ := hw.2
    have err := retryScheduleError (Z w) (ready w) (failure w) (kill w) H L₀ (n-1) J J0
      (windows w hw.1) (step w) (report w) few t ht
    rw [same w,sub_zero] at err
    have cast : ((n-1:ℕ):ℝ)+1≤1+(n:ℝ) := by
      have l : ((n-1:ℕ):ℝ)≤(n:ℝ) := by exact_mod_cast Nat.sub_le n 1
      linarith
    have er := err.trans (mul_le_mul_of_nonneg_left cast (by positivity :
      0≤2*J*((H:ℝ)+L₀+1)))
    exact not_le_of_gt h (er.trans budget.le)
  exact (retryJointWindowFailure μ ready failure kill kStop killBound readyKnown failKnown
    m hm premise error trial sub).trans tail

#print axioms markedRestart_prefix
#print axioms retrySafeOnPath
#print axioms retryOneAttemptAtStop
#print axioms retrySynchronizedTwoBlocks
#print axioms retryClockRules
#print axioms retryAllFail
#print axioms retryScheduleError
#print axioms retryStoppedError


set_option maxHeartbeats 1000000 in
/-- The synchronization and continuation events on the unread block at
an actual stopping history. Extra rows can be reserved to test a trial
even when the comparison itself stops in the middle of the block. -/
theorem retrySynchronizedAtStop {d : ℕ} {I L F : Type*}
    [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {T : Table (Cell d) I L} (G : Geometry F T) (noLoop : ∀ i l, T i l≠some (0,i))
    (a : ℝ≥0∞) (ha : a≤1) (weak : 2⁻¹≤a)
    (holdHalf : ∀ i, (1/2:ℝ)≤((PMF.uniformOfFintype L).toMeasure).real {l | T i l=none})
    (s₁ s₂ : Cell d×I×Marks (Cell d) I) (h m M : ℕ) (height : ∀ i, G.parent^[h] i=G.root)
    (A : (Fin h → Rows I L) → Finset (Cell d)) (C V : ℝ) (C0 : 0≤C)
    (green : ∀ x, proposalGreenSum T G.root x m m a ha≤C/(1+‖x‖)^2)
    (support : ∀ w, w∈Set.pi univ (fun _ : Fin h => forcingRows G.label) →
      MarkSupport (A w:Set (Cell d)) (run T s₁ (List.ofFn w)).2.2 ∧
      MarkSupport (A w:Set (Cell d)) (run T s₂ (List.ofFn w)).2.2 ∧ retryPotential (A w)≤V)
    (τ : (Fin M → Rows I L) → ℕ) (stop : ProposalStoppingRule τ)
    (w₀ : Fin M → Rows I L) (fit : τ w₀+(h+m)≤M) :
    let ν := tickLaw I L a ha
    let B := Set.pi univ (fun _ : Fin h => forcingRows G.label)
    let μ := words ν M
    let past := stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w₀}
    let Q := ProbabilityTheory.cond μ past
    let read := proposalSuffix (τ w₀) (h+m) fit
    let blocks := fun w => (proposalPrefix h (Nat.le_add_right h m) (read w),
      proposalSuffix h m le_rfl (read w))
    let c := ((((Fintype.card L : ℝ≥0∞)⁻¹*(2:ℝ≥0∞)⁻¹)^Fintype.card I)^h).toReal
    μ past≠0 →
    0<c ∧ c*Real.exp (-(2*(1-a.toReal)*C*V))≤Q.real (blocks ⁻¹'
      {z | z.1∈B ∧
        (run T s₁ (List.ofFn z.1)).2.1=G.root ∧ (run T s₂ (List.ofFn z.1)).2.1=G.root ∧
        z.2∈retryJointAgreement T G.root
          (run T s₁ (List.ofFn z.1)).2.2 (run T s₂ (List.ofFn z.1)).2.2 m}) := by
  intro ν B μ past Q read blocks c mass
  have first := stoppedSuffixLaw ν τ stop w₀ fit mass
  have second := proposalSplitLaw ν (h+m) h m le_rfl
  have preserve : MeasurePreserving blocks Q ((words ν h).prod (words ν m)) := second.comp first
  rw [Measure.real,preserve.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet]
  exact retrySynchronizedTwoBlocks G noLoop a ha weak holdHalf s₁ s₂ h m height A C V C0 green support

/-- Pass from a certified synchronized success to the upper bound on
another failure. This complement is under the start history alone. -/
theorem retryFailureFromTrialSuccess {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (success failed : Set Ω) (p : ℝ)
    (good : success⊆failedᶜ) (chance : p≤Q.real success) :
    Q failed≤ENNReal.ofReal (1-p) := by
  have h := chance.trans (measureReal_mono (μ := Q) good)
  rw [measureReal_compl (Set.to_countable failed).measurableSet,measureReal_univ_eq_one] at h
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  change Q.real failed≤1-p
  linarith only [h]

#print axioms retrySynchronizedAtStop


/-- The failure predicate for a synchronization attempt: a failed forcing
block at its end, or the first disagreement of translated increments or
types afterwards. The clock supplies the first such tick before killing. -/
def retryObservedFailure {Ω G : Type*} (force : Ω → ℕ → Prop)
    (offset : Ω → ℕ → G) (sameType : Ω → ℕ → Prop) (h : ℕ)
    (w : Ω) (s t : ℕ) : Prop :=
  (t=s+h ∧ ¬force w s) ∨
    (s+h<t ∧ (offset w t≠offset w (s+h) ∨ ¬sameType w t))

theorem retryObservedFailure_known {A G : Type*} {M : ℕ}
    (force : (Fin M → A) → ℕ → Prop) (offset : (Fin M → A) → ℕ → G)
    (sameType : (Fin M → A) → ℕ → Prop) (h : ℕ)
    (forceKnown : ∀ s w v, (∀ i : Fin M, i.val<s+h → w i=v i) → (force w s ↔ force v s))
    (offsetKnown : ∀ t w v, (∀ i : Fin M, i.val<t → w i=v i) → offset w t=offset v t)
    (typeKnown : ∀ t w v, (∀ i : Fin M, i.val<t → w i=v i) → (sameType w t ↔ sameType v t)) :
    ∀ s t w v, (∀ i : Fin M, i.val<t → w i=v i) →
      (retryObservedFailure force offset sameType h w s t ↔
        retryObservedFailure force offset sameType h v s t) := by
  intro s t w v rows
  by_cases atEnd : t=s+h
  · have sameForce := forceKnown s w v (fun i hi => rows i (atEnd.symm ▸ hi))
    simp [retryObservedFailure,atEnd,sameForce]
  · by_cases after : s+h<t
    · have atStart := offsetKnown (s+h) w v (fun i hi => rows i (hi.trans after))
      simp [retryObservedFailure,atEnd,after,offsetKnown t w v rows,atStart,typeKnown t w v rows]
    · simp [retryObservedFailure,atEnd,after]

theorem retryObservedFailure_noFailure {Ω G : Type*} (force : Ω → ℕ → Prop)
    (offset : Ω → ℕ → G) (sameType : Ω → ℕ → Prop) (h : ℕ)
    (w : Ω) (s kill : ℕ) (forced : force w s)
    (agree : ∀ t, s+h<t → t<kill → offset w t=offset w (s+h) ∧ sameType w t) :
    retryFailureTick (retryObservedFailure force offset sameType h w) kill s=kill := by
  apply le_antisymm (retryFailure_bounded _ _ _)
  by_contra! live
  have h' := (firstRecordTick_spec
    (fun t => s<t ∧ retryObservedFailure force offset sameType h w s t) kill).2.2 live
  rcases h'.2 with ⟨_,fail⟩ | ⟨after,err⟩
  · exact fail forced
  · exact err.elim (fun ne => ne (agree _ after live).1) (fun ne => ne (agree _ after live).2)

#print axioms retryObservedFailure_noFailure


universe uRetry

/-- Discharge the raw conditional retry inequality from a successful-block
certificate with logarithmic trace cost. -/
theorem retryTrialRateFromLog (c K ε : ℝ) (cp : 0<c) (small : K*ε≤0.0005) :
    ∀ᶠ m : ℕ in atTop, ∀ {Ω : Type uRetry} [Finite Ω] [MeasurableSpace Ω]
      [MeasurableSingletonClass Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
      (success failed : Set Ω), success⊆failedᶜ →
      c*Real.exp (-(K*ε*Real.log m))≤Q.real success →
      Q failed≤ENNReal.ofReal (1-(m:ℝ)^(-0.001:ℝ)) := by
  filter_upwards [retryOneThousandth c K ε cp small] with m lower
  intro Ω _ _ _ Q _ success failed disjoint chance
  exact retryFailureFromTrialSuccess Q success failed _ disjoint (lower.trans chance)

#print axioms retryTrialRateFromLog

end ORRW.Theorem11.Coupling
