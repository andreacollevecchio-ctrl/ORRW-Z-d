import JumpCount

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Classical

namespace ORRW.Theorem11.JumpClock

open ProposalArrays PathMaximum TypeSynchronization Coupling

variable {G I L : Type*} [AddCommGroup G]

noncomputable def freshCount (T : Table G I L) (o : I) (w : List (Rows I L)) : ℝ :=
  jumpCount T (0,o,∅) w

noncomputable def cutState (T : Table G I L) (o : I) (u : List (Rows I L)) : State G I :=
  run T (0,o,∅) u

noncomputable def cutError (T : Table G I L) (o : I) (u v : List (Rows I L)) : ℝ :=
  (jumpCount T (cutState T o u) v : ℝ) - freshCount T (cutState T o u).2.1 v

/-- The original and refreshed walks read exactly the same suffix. -/
noncomputable def cutPath (T : Table G I L) (o : I) {i j : ℕ} (u : Fin i → Rows I L)
    (fresh : Bool) (v : Fin j → Rows I L) : ℕ → G × I :=
  let s := cutState T o (List.ofFn u)
  path T (if fresh then (s.1,s.2.1,∅) else s) (List.ofFn v)

noncomputable abbrev scale (n : ℕ) := (n:ℝ)^(0.06:ℝ)
noncomputable abbrev searchSpan (n : ℕ) := ⌈(n:ℝ)^(0.035:ℝ)⌉₊
noncomputable abbrev attempts (n : ℕ) := ⌈(n:ℝ)^(0.003:ℝ)⌉₊
noncomputable abbrev failRate (n : ℕ) := ENNReal.ofReal (1-(n:ℝ)^(-0.001:ℝ))

variable [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]

abbrev Word (I L : Type*) (n : ℕ) := Fin n → Rows I L

/-- The window and stopped-trial inputs of the deterministic-cut splice. Once
the prefix u is fixed, the retry clock starts at zero on the unread word. The
window exception is measured on the joint law, allowing it to depend on u. -/
structure CutRetry (T : Table G I L) (ν : Measure (Rows I L)) [IsProbabilityMeasure ν]
    (o : I) (i j h : ℕ) where
  ready : Word I L i → Word I L j → ℕ → Prop
  force : Word I L i → Word I L j → ℕ → Prop
  valid : Set (Word I L i × Word I L j)
  sync : ∀ u v a, force u v a →
    (cutPath T o u false v (a+h)).2 = (cutPath T o u true v (a+h)).2
  readyKnown : ∀ u t v w, (∀ k : Fin j, k.val<t → v k=w k) → (ready u v t ↔ ready u w t)
  forceKnown : ∀ u a v w, (∀ k : Fin j, k.val<a+h → v k=w k) → (force u v a ↔ force u w a)
  windows : ∀ u v, (u,v) ∈ valid → ∀ a, a+searchSpan (i+j) ≤ j →
    ∃ t, a ≤ t ∧ t<a+searchSpan (i+j) ∧ ready u v t
  trial : ∀ u b, b < attempts (i+j) → ∀ v,
    let fail := observed (cutPath T o u false) (cutPath T o u true) (force u) h
    let τ := fun w => retryStartTick (ready u w) (fail w) j b
    let E := stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ v}
    τ v < j → (words ν j) E ≠ 0 →
      (cond (words ν j) E) {w | retryFailureTick (fail w) j (τ w) < j} ≤ failRate (i+j)
  windowMass : ((words ν i).prod (words ν j)).real validᶜ ≤ 1/((i+j:ℕ):ℝ)^4

private theorem fiberBound {A B : Type*} [Finite A] [Finite B] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    (P : Measure A) (Q : Measure B) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (E : Set (A × B)) (p : ℝ) (bound : ∀ a, Q.real (Prod.mk a ⁻¹' E) ≤ p) :
    (P.prod Q).real E ≤ p := by
  let f := E.indicator (fun _ => (1:ℝ))
  have each (a : A) : (∫ b, f (a,b) ∂Q) ≤ p := by
    have eqn : (fun b => f (a,b)) = (Prod.mk a ⁻¹' E).indicator (fun _ => (1:ℝ)) := by
      funext b
      by_cases hb : (a,b) ∈ E <;> simp [f,Set.indicator_apply,hb]
    rw [eqn]
    exact (show integral Q ((Prod.mk a ⁻¹' E).indicator (fun _ => (1:ℝ))) =
      Q.real (Prod.mk a ⁻¹' E) from integral_indicator_one (Set.to_countable _).measurableSet).le.trans (bound a)
  rw [← integral_indicator_one (μ := P.prod Q) (Set.to_countable E).measurableSet]
  change (∫ z, f z ∂P.prod Q) ≤ p
  rw [integral_prod _ Integrable.of_finite]
  simpa only [integral_const,measureReal_univ_eq_one,one_smul] using
    integral_mono (μ := P) Integrable.of_finite (integrable_const p) each

/-- A deterministic cut has a small count error on the very retry schedule
used for positions. The terminal tick costs at most one unmatched indicator. -/
theorem cutRetryTail (T : Table G I L) (ν : Measure (Rows I L)) [IsProbabilityMeasure ν]
    (o : I) (i j h : ℕ) (hp : 0<h) (hm : 1 ≤ i+j) (R : CutRetry T ν o i j h)
    (budget : ((searchSpan (i+j):ℝ)+h+1)*(1+(attempts (i+j):ℝ)) ≤ ((i+j:ℕ):ℝ)^(0.05:ℝ)) :
    let bad := {z : Word I L i × Word I L j |
      ((i+j:ℕ):ℝ)^(0.05:ℝ) < |cutError T o (List.ofFn z.1) (List.ofFn z.2)|}
    ((words ν i).prod (words ν j)).real bad ≤ 
      ((words ν i).prod (words ν j)).real R.validᶜ + Real.exp (-((i+j:ℕ):ℝ)^(0.002:ℝ)) := by
  intro bad
  let n := i+j
  let μ := (words ν i).prod (words ν j)
  have each (u : Word I L i) :
      (words ν j).real (Prod.mk u ⁻¹' (R.valid ∩ bad)) ≤ Real.exp (-(n:ℝ)^(0.002:ℝ)) := by
    let X := cutPath T o u (j:=j) false
    let Y := cutPath T o u (j:=j) true
    let fail := observed X Y (R.force u) h
    let kill := fun _ : Word I L j => j
    let P := Prod.mk u ⁻¹' R.valid
    let E := Prod.mk u ⁻¹' bad
    have stop : ProposalStoppingRule kill := fun _ _ _ => rfl
    have known (f : Bool) (t : ℕ) (v w : Word I L j) (past : ∀ k : Fin j, k.val<t → v k=w k) :
        cutPath T o u f v t = cutPath T o u f w t := by
      simp only [cutPath,path,proposalReadPrefix_eq t v w past]
    have fk := retryObservedFailure_known (R.force u) (fun v t => (X v t).1-(Y v t).1)
      (fun v t => (X v t).2=(Y v t).2) h (R.forceKnown u)
      (fun t v w past => by simp only [X,Y,known false t v w past,known true t v w past])
      (fun t v w past => by simp only [X,Y,known false t v w past,known true t v w past])
    apply retryJointWindowFailure (words ν j) (R.ready u) fail kill stop (fun _ => le_rfl)
      (R.readyKnown u) fk n hm P E (fun b hb v => R.trial u b hb v)
    intro v hv
    apply Classical.byContradiction
    intro absent
    let N := attempts n-1
    let s := retryStartTick (R.ready u v) (fail v) j N
    have last : retryFailureTick (fail v) j s = j :=
      le_antisymm (retryFailure_bounded _ _ _) (le_of_not_gt absent)
    have charge := unmatched_retry X Y (R.force u) (R.ready u v) v j (searchSpan n) h N hp
      (R.sync u v) (R.windows u v hv.1) last j le_rfl
    let st := cutState T o (List.ofFn u)
    have tr : jumpCount T (st.1,st.2.1,∅) (List.ofFn v) = jumpCount T (0,st.2.1,∅) (List.ofFn v) := by
      simpa only [translate,add_zero] using jumpCount_translate T st.1 (0,st.2.1,∅) (List.ofFn v)
    have delta := jumpCount_error T st (st.1,st.2.1,∅) (List.ofFn v)
    rw [tr,List.length_ofFn] at delta
    have small : |cutError T o (List.ofFn u) (List.ofFn v)| ≤ 
        ((searchSpan n:ℝ)+h+1)*(N+1:ℝ) := delta.trans charge
    have nt : (N:ℝ) ≤ (attempts n:ℝ) := by exact_mod_cast Nat.sub_le (attempts n) 1
    have le := mul_le_mul_of_nonneg_left (show (N:ℝ)+1 ≤ 1+(attempts n:ℝ) by linarith)
      (show 0 ≤ (searchSpan n:ℝ)+h+1 by positivity)
    exact (not_lt_of_ge ((small.trans le).trans budget)) hv.2
  have joint := fiberBound (words ν i) (words ν j) (R.valid ∩ bad) _ each
  have incl : bad ⊆ R.validᶜ ∪ (R.valid ∩ bad) := by
    intro z hz
    by_cases hv : z ∈ R.valid
    · exact Or.inr ⟨hv,hz⟩
    · exact Or.inl hv
  exact (measureReal_mono (μ:=μ) incl).trans ((measureReal_union_le _ _).trans (add_le_add_left joint _))

/-- Count splice failure on one ordered iid word. -/
def badCut (T : Table G I L) (o : I) (p n : ℕ) : Set (Word I L n) :=
  {w | scale n < |cutError T o ((List.ofFn w).take p) ((List.ofFn w).drop p)|}

private theorem take_join {A : Type*} {i : ℕ} (u : Fin i → A) (v : List A) :
    (List.ofFn u ++ v).take i = List.ofFn u := by
  exact (congrArg (fun k => (List.ofFn u ++ v).take k) (List.length_ofFn (f:=u)).symm).trans
    (by rw [List.take_left])

private theorem drop_join {A : Type*} {i : ℕ} (u : Fin i → A) (v : List A) :
    (List.ofFn u ++ v).drop i = v := by
  exact (congrArg (fun k => (List.ofFn u ++ v).drop k) (List.length_ofFn (f:=u)).symm).trans
    (by rw [List.drop_left])

/-- Uniform retry inputs are needed only for large horizons. A fourth-power
window tail already pays for the union over all synchronization candidates. -/
def RetryHypotheses (T : Table G I L) (ν : Measure (Rows I L)) [IsProbabilityMeasure ν] (h : ℕ) :=
  ∀ᶠ n : ℕ in atTop, ∀ o i j, i+j=n → Nonempty (CutRetry T ν o i j h)

theorem badCutBound (T : Table G I L) (ν : Measure (Rows I L)) [IsProbabilityMeasure ν]
    (h : ℕ) (hp : 0<h) (retry : RetryHypotheses T ν h) :
    ∀ᶠ n : ℕ in atTop, ∀ o p, p ≤ n → (words ν n).real (badCut T o p n) ≤ 1/(n:ℝ)^3 := by
  filter_upwards [retry,retryErrorBudget (1/2) (by norm_num) h,retryPolynomialFailure,
    eventually_ge_atTop 2] with n data budget tiny hn
  intro o p pn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le pn
  let m : ℝ := (p+j:ℕ)
  have two : 2 ≤ m := by
    change (2:ℝ) ≤ ((p+j:ℕ):ℝ)
    exact_mod_cast hn
  have mp : 0<m := by linarith
  have one : 1 ≤ m := by linarith
  obtain ⟨R⟩ := data o p j rfl
  have b := cutRetryTail T ν o p j h hp (by omega) R (by simpa [searchSpan,attempts] using budget.le)
  let F := fun w : List (Rows I L) => scale (p+j) < |cutError T o (w.take p) (w.drop p)|
  change (words ν (p+j)).real {w | F (List.ofFn w)} ≤ _
  rw [eventAppend ν p j F]
  have incl : {z : Word I L p × Word I L j | F (List.ofFn z.1 ++ List.ofFn z.2)} ⊆
      {z | m^(0.05:ℝ) < |cutError T o (List.ofFn z.1) (List.ofFn z.2)|} := by
    intro z hz
    simp only [Set.mem_setOf_eq,F,take_join,drop_join] at hz
    exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le one (by norm_num : (0.05:ℝ) ≤ 0.06)) hz
  have tail : Real.exp (-m^(0.002:ℝ)) ≤ 1/m^4 := by
    refine tiny.trans ?_
    rw [Real.rpow_neg mp.le]
    change (m^((450:ℕ):ℝ))⁻¹ ≤ 1/m^4
    rw [Real.rpow_natCast,← one_div]
    exact one_div_le_one_div_of_le (pow_pos mp _) (pow_le_pow_right₀ one (by decide : 4 ≤ 450))
  refine (measureReal_mono incl).trans (b.trans ((add_le_add R.windowMass tail).trans ?_))
  change 1/m^4+1/m^4 ≤ 1/m^3
  rw [← add_div,div_le_div_iff₀ (pow_pos mp 4) (pow_pos mp 3)]
  calc
    (1+1)*m^3 = m^3*2 := by ring
    _ ≤ m^3*m := mul_le_mul_of_nonneg_left two (pow_nonneg mp.le _)
    _ = 1*m^4 := by ring

#print axioms cutRetryTail
#print axioms badCutBound

noncomputable def spliceError (T : Table G I L) (o : I) (u v : List (Rows I L)) : ℝ :=
  freshCount T o (u++v) - freshCount T o u - freshCount T o v

omit [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L] in
private theorem countRange (T : Table G I L) (s r : State G I) (w : List (Rows I L)) :
    |(jumpCount T s w : ℝ) - jumpCount T r w| ≤ w.length := by
  have a : (jumpCount T s w : ℝ) ≤ w.length := by exact_mod_cast jumpCount_le_length T s w
  have b : (jumpCount T r w : ℝ) ≤ w.length := by exact_mod_cast jumpCount_le_length T r w
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (jumpCount T s w), Nat.cast_nonneg (α:=ℝ) (jumpCount T r w)]

omit [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L] in
private theorem spliceRange (T : Table G I L) (o : I) (u v : List (Rows I L)) :
    |spliceError T o u v| ≤ v.length := by
  simpa only [spliceError,freshCount,jumpCount_append,Nat.cast_add,add_sub_cancel_left,cutState]
    using countRange T (cutState T o u) (0,o,∅) v

omit [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L] in
private theorem count_cut (T : Table G I L) (o : I) (u v : List (Rows I L)) :
    freshCount T o (u++v) = freshCount T o u + freshCount T (cutState T o u).2.1 v +
      cutError T o u v := by
  simp only [freshCount,cutError,cutState,jumpCount_append,Nat.cast_add]
  ring

omit [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L] in
/-- At a forcing block end the two empty-mark continuations start with the
same type and read the identical remaining word. Their counts cancel. -/
private theorem commonCut (T : Table G I L) (o : I) (u b v : List (Rows I L))
    (same : (cutState T o (u++b)).2.1=(cutState T o b).2.1) (D : ℝ)
    (left : |cutError T o (u++b) v| ≤ D) (right : |cutError T o b v| ≤ D) :
    |spliceError T o u (b++v)| ≤ 2*D+2*b.length := by
  have a := count_cut T o (u++b) v
  rw [same] at a
  have c := count_cut T o b v
  have pre := spliceRange T o u b
  unfold spliceError at pre ⊢
  rw [← List.append_assoc]
  rw [abs_le] at pre left right ⊢
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) b.length]

omit [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L] in
private theorem afterBlock (T : Table G I L) (o : I) (B : Set (Rows I L)) (h : ℕ) (hp : 0<h)
    (force : ∀ (s : State G I) (b : List (Rows I L)), b.length=h →
      (∀ r ∈ b, r ∈ B) → (run T s b).2.1=o)
    (u w : List (Rows I L)) (k : ℕ) (fit : k*h ≤ w.length) (hit : ¬Avoid B h k w)
    (D : ℝ) (ok : ∀ p, 0<p → p ≤ k*h →
      |cutError T o ((u++w).take (u.length+p)) ((u++w).drop (u.length+p))| ≤ D ∧
      |cutError T o (w.take p) (w.drop p)| ≤ D) :
    |spliceError T o u w| ≤ 2*D+2*((k*h:ℕ):ℝ) := by
  obtain ⟨a,b,v,rfl,hb,hl,good⟩ := findBlock B h k w fit hit
  have len : (a++b).length ≤ k*h := by simpa [hb] using hl
  have pos : 0 < (a++b).length := by rw [List.length_append,hb]; omega
  have cuts := ok _ pos len
  have lengths : u.length+(a++b).length=(u++(a++b)).length := by simp
  simp only [← List.append_assoc u (a++b) v,lengths,List.take_left,List.drop_left] at cuts
  have first : (cutState T o (u++(a++b))).2.1=o := by
    simpa only [cutState,run,List.foldl_append] using force (cutState T o (u++a)) b hb good
  have second : (cutState T o (a++b)).2.1=o := by
    simpa only [cutState,run,List.foldl_append] using force (cutState T o a) b hb good
  have common := commonCut T o u (a++b) v (first.trans second.symm) D cuts.1 cuts.2
  have bound : ((a++b).length:ℝ) ≤ (k*h:ℕ) := by exact_mod_cast len
  linarith only [common,bound]

omit [Fintype I] [Fintype L] [MeasurableSingletonClass L] in
private theorem suffixLaw (ν : Measure (Rows I L)) [IsProbabilityMeasure ν] (i j : ℕ) :
    MeasurePreserving (Prod.snd : Word I L i × Word I L j → Word I L j)
      ((words ν i).prod (words ν j)) (words ν j) :=
  ⟨measurable_snd, by rw [Measure.map_snd_prod,measure_univ,one_smul]⟩

/-- Independence from the entire prefix word, together with the fresh root marginal. -/
theorem freshCount_independent (T : Table G I L) (ν : Measure (Rows I L)) [IsProbabilityMeasure ν]
    (o : I) (i j : ℕ) :
    let μ := (words ν i).prod (words ν j)
    let C := fun v : Word I L j => freshCount T o (List.ofFn v)
    IndepFun (Prod.fst : Word I L i × Word I L j → _) (C ∘ Prod.snd) μ ∧
      μ.map (C ∘ Prod.snd) = (words ν j).map C := by
  intro μ C
  have ind : IndepFun (Prod.fst : Word I L i × Word I L j → _) Prod.snd μ := by
    apply (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable).2
    change ((words ν i).prod (words ν j)).map id=_
    simp [μ]
  refine ⟨ind.comp measurable_id (measurable_of_countable C),?_⟩
  rw [← Measure.map_map (measurable_of_countable C) measurable_snd, (suffixLaw ν i j).map_eq]

private theorem scale_mono {m n : ℕ} (h : m ≤ n) : scale m ≤ scale n :=
  Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h) (by norm_num)

/-- All candidate times are deterministic when applying the splice probabilities.
Only after taking their union do we choose the successful block in the suffix. -/
private theorem synchronizedMoment (T : Table G I L) (ν : Measure (Rows I L)) [IsProbabilityMeasure ν]
    (o : I) (B : Set (Rows I L)) (h : ℕ) (hp : 0<h)
    (force : ∀ (s : State G I) (b : List (Rows I L)), b.length=h →
      (∀ r ∈ b, r ∈ B) → (run T s b).2.1=o)
    (q : ℝ) (qp : 0 ≤ q) (miss : (words ν h).real {w | ¬∀ r ∈ List.ofFn w, r ∈ B} ≤ q)
    (i j k : ℕ) (jp : 1 ≤ j) (fit : k*h ≤ j) (tiny : q^k*(j:ℝ)^205 ≤ 1)
    (kf : (k:ℝ) ≤ scale j)
    (first : ∀ p, p ≤ i+j → (words ν (i+j)).real (badCut T o p (i+j)) ≤ 1/((i+j:ℕ):ℝ)^3)
    (second : ∀ p, p ≤ j → (words ν j).real (badCut T o p j) ≤ 1/(j:ℝ)^3) :
    Real.sqrt (∫ z : Word I L i × Word I L j, spliceError T o (List.ofFn z.1) (List.ofFn z.2)^2
      ∂(words ν i).prod (words ν j)) ≤ (2*(h:ℝ)+4)*scale (i+j) := by
  let n := i+j
  let μ := (words ν i).prod (words ν j)
  let F := fun b : Fin j => {z : Word I L i × Word I L j |
    let w := List.ofFn z.1 ++ List.ofFn z.2
    scale n < |cutError T o (w.take (i+(b.val+1))) (w.drop (i+(b.val+1)))|}
  let S := fun b : Fin j => (Prod.snd : Word I L i × Word I L j → _) ⁻¹' badCut T o (b.val+1) j
  let A := {w : Word I L j | Avoid B h k (List.ofFn w)}
  let bad := (Prod.snd ⁻¹' A : Set (Word I L i × Word I L j)) ∪ ⋃ b, F b ∪ S b
  let Z := fun z : Word I L i × Word I L j => spliceError T o (List.ofFn z.1) (List.ofFn z.2)
  have jn : j ≤ n := by dsimp [n]; omega
  have j1 : (1:ℝ) ≤ j := by exact_mod_cast jp
  have j0 : (0:ℝ)<j := by linarith
  have jnr : (j:ℝ) ≤ n := by exact_mod_cast jn
  have frac : 1/(n:ℝ)^3 ≤ 1/(j:ℝ)^3 :=
    one_div_le_one_div_of_le (pow_pos j0 _) (pow_le_pow_left₀ j0.le jnr 3)
  have sndMass (E : Set (Word I L j)) : μ.real (Prod.snd ⁻¹' E) = (words ν j).real E := by
    simp only [Measure.real,μ,(suffixLaw ν i j).measure_preimage (Set.to_countable E).measurableSet.nullMeasurableSet]
  have fmass (b : Fin j) : μ.real (F b) ≤ 1/(j:ℝ)^3 := by
    let p := i+(b.val+1)
    let P := fun w : List (Rows I L) => scale n < |cutError T o (w.take p) (w.drop p)|
    have eqn := eventAppend ν i j P
    change (words ν n).real (badCut T o p n)=μ.real (F b) at eqn
    rw [←eqn]
    exact (first p (by dsimp [n,p]; omega)).trans frac
  have one (b : Fin j) : μ.real (F b ∪ S b) ≤ 2*(1/(j:ℝ)^3) := by
    have s : μ.real (S b) ≤ 1/(j:ℝ)^3 := (sndMass _).le.trans (second _ (by omega))
    linarith only [measureReal_union_le (μ:=μ) (F b) (S b),fmass b,s]
  have union := (measureReal_iUnion_fintype_le (μ:=μ) (fun b => F b ∪ S b)).trans
    (Finset.sum_le_sum (s:=Finset.univ) (fun b _ => one b))
  have pb : μ.real bad ≤ q^k+(j:ℝ)*(2*(1/(j:ℝ)^3)) := by
    refine (measureReal_union_le _ _).trans (add_le_add ((sndMass A).le.trans
      (avoidProbability ν B h q qp miss k j fit)) ?_)
    simpa using union
  have good (z) (clear : z ∉ bad) : |Z z| ≤ 2*scale n+2*((k*h:ℕ):ℝ) := by
    apply afterBlock T o B h hp force (List.ofFn z.1) (List.ofFn z.2) k
      (by simpa only [List.length_ofFn] using fit) (fun hit => clear (Or.inl hit))
    intro p pp pk
    let b : Fin j := ⟨p-1,by omega⟩
    have num : b.val+1=p := by dsimp [b]; omega
    have ok : z ∉ F b ∪ S b := fun hz => clear (Or.inr (Set.mem_iUnion.mpr ⟨b,hz⟩))
    have l : z ∉ F b := fun hz => ok (Or.inl hz)
    have r : z ∉ S b := fun hz => ok (Or.inr hz)
    simp only [F,Set.mem_setOf_eq,num,not_lt] at l
    simp only [S,Set.mem_preimage,badCut,Set.mem_setOf_eq,num,not_lt] at r
    exact ⟨by simpa only [List.length_ofFn] using l,r.trans (scale_mono jn)⟩
  have cap (z) (_ : z ∈ bad) : |Z z| ≤ j := by
    simpa only [Z,List.length_ofFn] using spliceRange T o (List.ofFn z.1) (List.ofFn z.2)
  have sx : 0 ≤ scale n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have est := GridCoupling.spliceMoment μ Z 2 Integrable.of_finite bad
    (Set.to_countable bad).measurableSet _ _ (by positivity) good cap
  simp only [sq_abs] at est
  have geom := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ j1 (by decide : 2 ≤ 205))
    (pow_nonneg qp k)).trans tiny
  have perf : (j:ℝ)*(2*(1/(j:ℝ)^3))*(j:ℝ)^2=2 := by
    field_simp [ne_of_gt j0]
    ring
  have rare : μ.real bad*(j:ℝ)^2 ≤ 3 := by
    have e := mul_le_mul_of_nonneg_right pb (sq_nonneg (j:ℝ))
    rw [add_mul,perf] at e
    linarith only [e,geom]
  have kg : ((k*h:ℕ):ℝ) ≤ (h:ℝ)*scale n := by
    rw [Nat.cast_mul,mul_comm (h:ℝ)]
    exact mul_le_mul_of_nonneg_right (kf.trans (scale_mono jn)) (Nat.cast_nonneg _)
  have sx1 : 1 ≤ scale n := Real.one_le_rpow (j1.trans jnr) (by norm_num)
  have sq := pow_le_pow_left₀ (by positivity : 0 ≤ 2*scale n+2*((k*h:ℕ):ℝ))
    (show 2*scale n+2*((k*h:ℕ):ℝ) ≤ (2+2*(h:ℝ))*scale n by linarith only [kg]) 2
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity,?_⟩
  have aux : (2+2*(h:ℝ))*scale n ≥ 0 := by positivity
  have stretch : (2+2*(h:ℝ))*scale n+2 ≤ (2*(h:ℝ)+4)*scale n := by linarith only [sx1]
  refine (est.trans (add_le_add sq rare)).trans ((le_trans ?_
    (pow_le_pow_left₀ (by linarith only [aux]) stretch 2)))
  nlinarith only [aux]

/-- The root word is the concatenation of two independent iid proposal words.
The second word alone drives the empty-mark root copy. -/
def ClockSplice (T : Table G I L) (ν : Measure (Rows I L)) [IsProbabilityMeasure ν]
    (o : I) (C : ℝ) : Prop :=
  ∀ i j : ℕ,
      let μ := (words ν i).prod (words ν j)
      let root := fun v : Word I L j => freshCount T o (List.ofFn v)
      IndepFun (Prod.fst : Word I L i × Word I L j → _) (root ∘ Prod.snd) μ ∧
      μ.map (root ∘ Prod.snd) = (words ν j).map root ∧
      Real.sqrt (∫ z : Word I L i × Word I L j,
        (freshCount T o (List.ofFn z.1 ++ List.ofFn z.2) -
          freshCount T o (List.ofFn z.1) - root z.2)^2 ∂μ) ≤ C*((i+j:ℕ):ℝ)^(0.06:ℝ)

/-- The manuscript's clock splice in L², with the unused rows supplying a copy
of the root count independent of the whole prefix. The constant works for
every pair of lengths, including empty prefixes and suffixes. -/
theorem jumpCountSplice (T : Table G I L) (ν : Measure (Rows I L)) [IsProbabilityMeasure ν]
    (o : I) (B : Set (Rows I L)) (h : ℕ) (hp : 0<h)
    (force : ∀ (s : State G I) (b : List (Rows I L)), b.length=h →
      (∀ r ∈ b, r ∈ B) → (run T s b).2.1=o)
    (q : ℝ) (qp : 0 ≤ q) (ql : q<1)
    (miss : (words ν h).real {w | ¬∀ r ∈ List.ofFn w, r ∈ B} ≤ q)
    (retry : RetryHypotheses T ν h) :
    ∃ C : ℝ, 0 ≤ C ∧ ClockSplice T ν o C := by
  obtain ⟨N,all⟩ := eventually_atTop.1 ((badCutBound T ν h hp retry).and (trialWindow h q qp ql))
  let C := (N:ℝ)+2*(h:ℝ)+4
  have cp : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,cp,?_⟩
  intro i j μ root
  obtain ⟨ind,law⟩ := freshCount_independent T ν o i j
  refine ⟨ind,law,?_⟩
  change Real.sqrt (∫ z : Word I L i × Word I L j, spliceError T o (List.ofFn z.1) (List.ofFn z.2)^2 ∂μ) ≤ C*scale (i+j)
  have sx : 0 ≤ scale (i+j) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  by_cases large : N ≤ j ∧ 1 ≤ j
  · let k := ⌊scale j⌋₊
    obtain ⟨fit,tiny⟩ := (all j large.1).2
    have kf : (k:ℝ) ≤ scale j := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have good := synchronizedMoment T ν o B h hp force q qp miss i j k large.2 fit tiny kf
      ((all (i+j) (by omega)).1 o) ((all j large.1).1 o)
    exact good.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [Nat.cast_nonneg (α:=ℝ) N]) sx)
  · have bound : (j:ℝ) ≤ C*scale (i+j) := by
      by_cases zero : j=0
      · simp only [zero,Nat.cast_zero]
        exact mul_nonneg cp (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      · have small : j ≤ N := by omega
        have one : (1:ℝ) ≤ ((i+j:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ i+j by omega)
        have jN : (j:ℝ) ≤ N := by exact_mod_cast small
        exact jN.trans ((show (N:ℝ) ≤ C by dsimp [C]; linarith [Nat.cast_nonneg (α:=ℝ) h]).trans
          (le_mul_of_one_le_right cp (Real.one_le_rpow one (by norm_num))))
    apply (Real.sqrt_le_iff).2
    refine ⟨mul_nonneg cp sx,?_⟩
    have pt (z : Word I L i × Word I L j) :
        spliceError T o (List.ofFn z.1) (List.ofFn z.2)^2 ≤ (C*scale (i+j))^2 := by
      have e := spliceRange T o (List.ofFn z.1) (List.ofFn z.2)
      rw [List.length_ofFn] at e
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (e.trans bound) 2
    simpa only [integral_const,measureReal_univ_eq_one,one_smul] using
      integral_mono (μ:=μ) Integrable.of_finite (integrable_const _) pt

/-- The same L² estimate on the single ordered word of length i+j: the last
count is computed by dropping the prefix and starting at the root with empty marks. -/
theorem clockSplice_onWord (T : Table G I L) (ν : Measure (Rows I L)) [IsProbabilityMeasure ν]
    (o : I) (C : ℝ) (bound : ClockSplice T ν o C) (i j : ℕ) :
    Real.sqrt (∫ w : Word I L (i+j),
      (freshCount T o (List.ofFn w) - freshCount T o ((List.ofFn w).take i)
        - freshCount T o ((List.ofFn w).drop i))^2 ∂words ν (i+j)) ≤ C*scale (i+j) := by
  let f := fun w : List (Rows I L) =>
    (freshCount T o w - freshCount T o (w.take i) - freshCount T o (w.drop i))^2
  have eqn := wordIntegral ν i j f
  simp only [f,take_join,drop_join] at eqn
  rw [eqn]
  exact (bound i j).2.2

/-- On the original word every prefix event factors from every event of the
root count on the unused rows, including the corresponding marginal laws. -/
theorem freshCount_prefixEvents (T : Table G I L) (ν : Measure (Rows I L)) [IsProbabilityMeasure ν]
    (o : I) (i j : ℕ) (past : Set (List (Rows I L))) (hits : Set ℝ) :
    (words ν (i+j)).real {w | (List.ofFn w).take i ∈ past ∧
      freshCount T o ((List.ofFn w).drop i) ∈ hits} =
    (words ν i).real {u | List.ofFn u ∈ past} *
      (words ν j).real {v | freshCount T o (List.ofFn v) ∈ hits} := by
  let P := fun w : List (Rows I L) => w.take i ∈ past ∧ freshCount T o (w.drop i) ∈ hits
  change (words ν (i+j)).real {w | P (List.ofFn w)}=_
  rw [eventAppend ν i j P]
  have rect : {z : Word I L i × Word I L j | P (List.ofFn z.1 ++ List.ofFn z.2)} =
      {u | List.ofFn u ∈ past} ×ˢ {v | freshCount T o (List.ofFn v) ∈ hits} := by
    ext z
    simp only [Set.mem_setOf_eq,P,take_join,drop_join,Set.mem_prod]
  simp only [rect,Measure.real,Measure.prod_prod,ENNReal.toReal_mul]

/-- The clock bound expressed with mathlib's L² seminorm on the ordered iid word. -/
theorem clockSplice_eLpNorm (T : Table G I L) (ν : Measure (Rows I L)) [IsProbabilityMeasure ν]
    (o : I) (C : ℝ) (bound : ClockSplice T ν o C) (i j : ℕ) :
    let f := fun w : Word I L (i+j) =>
      freshCount T o (List.ofFn w) - freshCount T o ((List.ofFn w).take i)
        - freshCount T o ((List.ofFn w).drop i)
    eLpNorm f 2 (words ν (i+j)) ≤ ENNReal.ofReal (C*scale (i+j)) := by
  intro f
  have hf : MemLp f 2 (words ν (i+j)) :=
    ⟨(measurable_of_countable _).aestronglyMeasurable,eLpNorm_lt_top_of_finite⟩
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) hf,
    show (2:ℝ≥0∞).toReal=(2:ℝ) by norm_num]
  have sq (w) : ‖f w‖^(2:ℝ)=(f w)^2 := by
    change |f w|^((2:ℕ):ℝ)=(f w)^2
    rw [Real.rpow_natCast,sq_abs]
  simp_rw [sq]
  apply ENNReal.ofReal_le_ofReal
  simpa only [Real.sqrt_eq_rpow,one_div] using clockSplice_onWord T ν o C bound i j

/-- On the uniform-label/Bernoulli proposal law the parent tree supplies
both path synchronization and the positive forcing-block probability. -/
theorem proposalJumpCountSplice [Nonempty L] (T : Table G I L) (o : I)
    (p : I → I) (l : I → L) (h : ℕ) (hp : 0<h)
    (fixes : p o=o) (height : ∀ i, p^[h] i=o) (hold : T o (l o)=none)
    (parentEdge : ∀ i, i ≠ o → ∃ d, T i (l i)=some (d,p i))
    (a : ℝ≥0∞) (ha : a ≤ 1) (weak : 2⁻¹ ≤ a)
    (retry : RetryHypotheses T (tickLaw I L a ha) h) :
    ∃ C : ℝ, 0 ≤ C ∧ ClockSplice T (tickLaw I L a ha) o C := by
  let B := forcingRows l
  let ν := tickLaw I L a ha
  let c := (((Fintype.card L : ℝ≥0∞)⁻¹*(2:ℝ≥0∞)⁻¹)^Fintype.card I)^h
  let E := Set.pi Set.univ (fun _ : Fin h => B)
  have force (s : State G I) (b : List (Rows I L)) (len : b.length=h) (good : ∀ r ∈ b, r ∈ B) :
      (run T s b).2.1=o := by
    rw [forcedBlockType T o p fixes s b (fun r hr => forcingRowsWork T o p l hold parentEdge r (good r hr)),len,height]
  have lb := forcingUniformLower l a ha weak h
  have c₁ : c ≤ 1 := lb.2.trans prob_le_one
  have cp : 0 < c.toReal := ENNReal.toReal_pos (ne_of_gt lb.1) ((lt_of_le_of_lt c₁ ENNReal.one_lt_top).ne)
  have cl : c.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top c₁
  apply jumpCountSplice T ν o B h hp force (1-c.toReal) (by linarith) (by linarith) _ retry
  have eqn : {w : Word I L h | ¬∀ x ∈ List.ofFn w, x ∈ B}=Eᶜ := by
    ext w
    simp [E,Set.mem_pi,List.mem_ofFn]
  rw [eqn,measureReal_compl (Set.to_countable E).measurableSet,measureReal_univ_eq_one]
  exact sub_le_sub_left (ENNReal.toReal_mono (measure_ne_top _ _) lb.2) 1

#print axioms freshCount_independent
#print axioms jumpCountSplice
#print axioms clockSplice_onWord
#print axioms freshCount_prefixEvents
#print axioms clockSplice_eLpNorm
#print axioms proposalJumpCountSplice

end ORRW.Theorem11.JumpClock
