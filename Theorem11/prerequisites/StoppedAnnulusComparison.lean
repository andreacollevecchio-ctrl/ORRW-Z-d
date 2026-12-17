import PeriodicCovariance
import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic


open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory

namespace ORRW.Theorem11.Coupling

open ProposalArrays PathMaximum TypeSynchronization

/-- The observations available at a stopping tick are exactly its time and
the proposals already read. The stopping rule is nonanticipating if changing
the unread rows cannot change the stopping tick. -/
def ProposalStoppingRule {A : Type*} {N : ℕ} (τ : (Fin N → A) → ℕ) : Prop :=
  ∀ w v, (∀ j : Fin N, j.val < τ w → w j = v j) → τ v = τ w

def proposalPrefix {A : Type*} {N : ℕ} (k : ℕ) (hk : k ≤ N) (w : Fin N → A) : Fin k → A :=
  fun j => w (Fin.castLE hk j)

def proposalSuffix {A : Type*} {N : ℕ} (k m : ℕ) (fit : k + m ≤ N) (w : Fin N → A) : Fin m → A :=
  fun j => w (Fin.castLE fit (Fin.natAdd k j))

def stoppedProposalHistory {A : Type*} {N : ℕ} (τ : (Fin N → A) → ℕ) (w : Fin N → A) :
    ℕ × List A :=
  (τ w, (List.ofFn w).take (τ w))

theorem prefixList {A : Type*} {N k : ℕ} (hk : k ≤ N) (w : Fin N → A) :
    List.ofFn (proposalPrefix k hk w) = (List.ofFn w).take k := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_take, min_eq_left hk]
  · intro j hj hj'
    simp only [List.getElem_ofFn, List.getElem_take]
    rfl

/-- The original prefix and the following finite block are independent and
have their product laws, with the remaining rows left in the original word. -/
theorem proposalSplitLaw {A : Type*} [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]
    (N k m : ℕ) (fit : k + m ≤ N) :
    MeasurePreserving (fun w => (proposalPrefix k (by omega : k ≤ N) w, proposalSuffix k m fit w))
      (iid ν N) ((iid ν k).prod (iid ν m)) := by
  let emb : Fin k ⊕ Fin m ↪ Fin N := finSumFinEquiv.toEmbedding.trans
    ⟨Fin.castLE fit, Fin.castLE_injective _⟩
  have p := selectRows ν emb
  have q := measurePreserving_sumPiEquivProdPi (fun _ : Fin k ⊕ Fin m => ν)
  convert q.comp p using 1

theorem stoppedHistoryAtom {A : Type*} {N : ℕ} (τ : (Fin N → A) → ℕ) (stop : ProposalStoppingRule τ)
    (w₀ : Fin N → A) (hk : τ w₀ ≤ N) :
    stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w₀} =
      proposalPrefix (τ w₀) hk ⁻¹' {proposalPrefix (τ w₀) hk w₀} := by
  classical
  ext w
  constructor
  · intro h
    have e : stoppedProposalHistory τ w = stoppedProposalHistory τ w₀ := h
    have sameTime : τ w = τ w₀ := congrArg Prod.fst e
    have sameRows : (List.ofFn w).take (τ w₀) = (List.ofFn w₀).take (τ w₀) := by
      simpa only [stoppedProposalHistory, sameTime] using congrArg Prod.snd e
    rw [← prefixList hk w, ← prefixList hk w₀] at sameRows
    exact List.ofFn_injective sameRows
  · intro h
    have sameRows : proposalPrefix (τ w₀) hk w = proposalPrefix (τ w₀) hk w₀ := h
    have sameTime : τ w = τ w₀ := stop w₀ w (fun j hj => by
      have q := congrFun sameRows ⟨j.val, hj⟩
      exact q.symm)
    change (τ w, (List.ofFn w).take (τ w)) = (τ w₀, (List.ofFn w₀).take (τ w₀))
    rw [sameTime, ← prefixList hk w, ← prefixList hk w₀, sameRows]

/-- At every positive-mass stopped history the unread block has exactly the
original iid law. Conditioning fixes only the observed prefix. -/
theorem stoppedSuffixLaw {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (ν : Measure A) [IsProbabilityMeasure ν] {N m : ℕ}
    (τ : (Fin N → A) → ℕ) (stop : ProposalStoppingRule τ) (w₀ : Fin N → A)
    (fit : τ w₀ + m ≤ N)
    (hpos : (iid ν N) (stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w₀}) ≠ 0) :
    MeasurePreserving (proposalSuffix (τ w₀) m fit)
      (ProbabilityTheory.cond (iid ν N) (stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w₀}))
      (iid ν m) := by
  classical
  let k := τ w₀
  have hk : k ≤ N := by omega
  let P := iid ν N
  let E := stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w₀}
  let C : Set (Fin k → A) := {proposalPrefix k hk w₀}
  let p := proposalPrefix (A:=A) k hk
  let s := proposalSuffix (A:=A) k m fit
  have ps := proposalSplitLaw ν N k m fit
  have em : E = p ⁻¹' C := stoppedHistoryAtom τ stop w₀ hk
  have measE : MeasurableSet E := (Set.to_countable E).measurableSet
  have mp : Measurable p := measurable_of_countable _
  have ms : Measurable s := measurable_of_countable _
  have mass (B : Set (Fin m → A)) (hb : MeasurableSet B) :
      P (E ∩ s ⁻¹' B) = (iid ν k) C * (iid ν m) B := by
    rw [em]
    change P ((fun w => (p w, s w)) ⁻¹' (C ×ˢ B)) = _
    rw [← Measure.map_apply ps.measurable ((measurableSet_singleton _).prod hb), ps.map_eq, Measure.prod_prod]
  have ec : P E = (iid ν k) C := by
    simpa only [preimage_univ, inter_univ, measure_univ, mul_one] using mass Set.univ MeasurableSet.univ
  refine ⟨ms, ?_⟩
  ext B hb
  rw [Measure.map_apply ms hb, ProbabilityTheory.cond_apply measE, mass B hb, ← ec,
    ← mul_assoc, ENNReal.inv_mul_cancel hpos (measure_ne_top _ _), one_mul]

end ORRW.Theorem11.Coupling

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators ENNReal InnerProductSpace ProbabilityTheory

namespace ORRW.Theorem11.Coupling

open ProposalArrays PathMaximum TypeSynchronization

/-- The conditional law on an atom of the observed history is obtained by
restricting the original sample to that atom and normalizing. -/
theorem condDistribHistoryAtom {A H : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace H] [MeasurableSingletonClass H] (P : Measure A) [IsFiniteMeasure P]
    (history : A → H) (mh : Measurable history) (h : H)
    (pos : P (history ⁻¹' {h}) ≠ 0) :
    condDistrib id history P h = ProbabilityTheory.cond P (history ⁻¹' {h}) := by
  let E := history ⁻¹' {h}
  have e : P.map history {h} = P E := Measure.map_apply mh (measurableSet_singleton _)
  ext B mb
  rw [condDistrib_apply_of_ne_zero measurable_id h (e ▸ pos) B, e, ProbabilityTheory.cond_apply (mh (measurableSet_singleton _)),
    Measure.map_apply (mh.prodMk measurable_id) ((measurableSet_singleton _).prod mb)]
  rfl

/-- An outer-probability upper bound transfers to a larger coupling. This
applies to events involving all real times without a measurability assumption
on the exceptional event itself. -/
theorem measureReal_preimage_le_of_preserving {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {P : Measure A} {Q : Measure B} [IsFiniteMeasure Q] {f : A → B}
    (pres : MeasurePreserving f P Q) (S : Set B) : P.real (f ⁻¹' S) ≤ Q.real S := by
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  exact (Measure.le_map_apply pres.measurable.aemeasurable S).trans_eq (congrArg (fun q : Measure B => q S) pres.map_eq)

/-- Attach the full history-conditioned proposal word through its unread
block, leaving the exact joint law of that block and its comparator intact. -/
theorem attachConditionedWord {Z A W : Type*} [MeasurableSpace Z] [MeasurableSpace A]
    [StandardBorelSpace A] [Nonempty A] [MeasurableSpace W] [Countable W] [MeasurableSingletonClass W]
    (P : Measure Z) (H : Measure A) (Q : Measure W)
    [IsProbabilityMeasure P] [IsProbabilityMeasure H]
    (read : A → W) (suffix : Z → W)
    (r : MeasurePreserving read H Q) (s : MeasurePreserving suffix P Q) :
    ∃ τ : Measure (Z × A), IsProbabilityMeasure τ ∧
      MeasurePreserving Prod.fst τ P ∧ MeasurePreserving Prod.snd τ H ∧
      ∀ᵐ z ∂τ, suffix z.1 = read z.2 := by
  have diagonal : MeasurableSet {z : W × W | z.1=z.2} :=
    (Set.to_countable _).measurableSet
  obtain ⟨τ,p,h,eq⟩ := extendCouplingAtGrid diagonal P H suffix read s.measurable r.measurable
    (s.map_eq.trans r.map_eq.symm)
  have prob : IsProbabilityMeasure τ := ⟨by rw [← Measure.fst_univ,p,measure_univ]⟩
  exact ⟨τ,prob,⟨measurable_fst,p⟩,⟨measurable_snd,h⟩,eq⟩

universe uRef

/-- At a stopping tick, couple the fresh restart from the observed type to
the horizon Brownian motion. This law carries the actual full proposal word
with its conditional law on the observed history and uses the very same
unread rows to drive the restart. -/
theorem stoppedBrownianCoupling {d : ℕ} {I L F : Type*}
    [Fintype I] [Fintype L] [Nonempty L] [Fintype F]
    [MeasurableSpace L] [MeasurableSingletonClass L]
    {T : Table (Cell d) I L} (G : Geometry F T) :
    ∃ m₀ : ℕ, ∀ (m : ℕ), m₀≤m → ∀ (a : ℝ≥0∞) (ha : a≤1), 2⁻¹≤a →
      ∀ N, m≤N → Splices T (tickLaw I L a ha) N →
      let ν := tickLaw I L a ha
      let R := words ν N
      let f := centeredWord T ν G.root N
      let J := Fin N → Rows I L
      ∀ (M : ℕ) (stop : (Fin M → Rows I L) → ℕ), ProposalStoppingRule stop →
        ∀ (w₀ : Fin M → Rows I L) (fit : stop w₀ + m ≤ M) (i : I),
        let A := Fin M → Rows I L
        let E := stoppedProposalHistory stop ⁻¹' {stoppedProposalHistory stop w₀}
        let H := ProbabilityTheory.cond (words ν M) E
        let read := proposalSuffix (stop w₀) m fit
        let state := run T (0,i,∅) ((List.ofFn w₀).take (stop w₀))
        (words ν M) E ≠ 0 →
        ∀ (Ω : Type uRef) [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] (P : Measure Ω)
          [IsProbabilityMeasure P] (U : ℝ → Ω → J → ℝ),
          (∀ z, U 0 z=0) → (∀ z j, Continuous (fun t => U t z j)) → (∀ t, Measurable (U t)) →
          IndependentIncrements P U →
          (∀ s t : ℝ, 0≤s → 0≤t → P.map (fun z => U t z-U s z)=
            (standardNormals J).map (fun w => Real.sqrt |t-s| • w)) →
          let Z := ((Fin (gridCount m) → Cell d × Cell d) × (Fin m → Rows I L)) × Ω
          ∃ π : Measure (Z × A),
            let B := fun t (z : Z × A) => weightedPath R f U t z.1.2
            IsProbabilityMeasure π ∧ MeasurePreserving Prod.snd π H ∧
            MeasurePreserving (fun z => z.1.2) π P ∧
            (∀ᵐ z ∂π, z.2 ∈ E) ∧
            (∀ z, B 0 z=0) ∧ (∀ z, Continuous (fun t => B t z)) ∧ (∀ t, Measurable (B t)) ∧
            IndependentIncrements π B ∧
            (∀ (u : Cell d) (s t : ℝ), 0≤s → 0≤t → π.map (fun z => ⟪u,B t z-B s z⟫_ℝ)=
              gaussianReal 0 (⟨|t-s|,abs_nonneg _⟩*horizonForm T ν G.root N u)) ∧
            π.real {z | ∃ t∈Icc (0:ℝ) (m:ℝ),
              (m:ℝ)^(0.49:ℝ)<‖proposalPath T state.2.1 (read z.2) t-B t z‖} ≤ (m:ℝ)^(-15:ℝ) := by
  classical
  obtain ⟨m₀,couple⟩ := coupledBrownianPath.{_, _, _, uRef} G
  refine ⟨m₀,?_⟩
  intro m hm a ha weak N mN sp ν R f J M stop hs w₀ fit i A E H read state pos Ω _ _ _ P _ U zero cont obs ind law Z
  haveI : IsProbabilityMeasure H := cond_isProbabilityMeasure pos
  haveI : Nonempty A := ⟨w₀⟩
  have readLaw := stoppedSuffixLaw ν stop hs w₀ fit pos
  obtain ⟨π,prob,rows,ref,atZero,cts,ms,indep,gauss,fail⟩ := couple m hm a ha weak N mN sp Ω P U zero cont obs ind law
  letI : IsProbabilityMeasure π := prob
  obtain ⟨τ,τprob,p,q,matchRows⟩ := attachConditionedWord π H (words ν m) read (fun z => z.1.2) readLaw rows
  letI : IsProbabilityMeasure τ := τprob
  let B := fun t (w : Z) => weightedPath R f U t w.2
  have support : ∀ᵐ z ∂τ, z.2 ∈ E :=
    q.quasiMeasurePreserving.ae (ae_cond_mem (Set.to_countable E).measurableSet)
  refine ⟨τ,τprob,q,ref.comp p,support,fun z => atZero z.1,fun z => cts z.1,fun t => (ms t).comp p.measurable,?_,?_,?_⟩
  · intro l t mono non
    have h := indep l t mono non
    exact liftIndependence p (fun (j : Fin l) w => B (t (j.val+1)) w-B (t j.val) w)
      (fun j => (ms (t (j.val+1))).sub (ms (t j.val))) h
  · intro u s t hs' ht
    exact (projectionLawOnCoupling p (fun w => ⟪u,B t w-B s w⟫_ℝ)
      ((continuous_const.inner continuous_id).measurable.comp ((ms t).sub (ms s)))).trans (gauss u s t hs' ht)
  · let bad₀ := {w : Z | ∃ t∈Icc (0:ℝ) (m:ℝ),
        (m:ℝ)^(0.49:ℝ)<‖proposalPath T state.2.1 w.1.2 t-B t w‖}
    let bad := {z : Z × A | ∃ t∈Icc (0:ℝ) (m:ℝ),
        (m:ℝ)^(0.49:ℝ)<‖proposalPath T state.2.1 (read z.2) t-B t z.1‖}
    have inc : bad ≤ᵐ[τ] Prod.fst ⁻¹' bad₀ := matchRows.mono (fun z h => by
      change (z ∈ bad) → z.1 ∈ bad₀
      intro hz
      obtain ⟨t,ht,he⟩ := hz
      refine ⟨t,ht,?_⟩
      change (m:ℝ)^(0.49:ℝ) < ‖proposalPath T state.2.1 z.1.1.2 t-B t z.1‖
      rw [h]
      exact he)
    have le : τ.real bad ≤ τ.real (Prod.fst ⁻¹' bad₀) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae inc)
    exact le.trans ((measureReal_preimage_le_of_preserving p bad₀).trans (fail state.2.1))

end ORRW.Theorem11.Coupling

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators ENNReal NNReal InnerProductSpace Matrix ProbabilityTheory

namespace ORRW.Theorem11.Coupling

open ProposalArrays PathMaximum

noncomputable def gaussianDensityConstant : ℝ := (Real.sqrt (2*Real.pi))⁻¹

/-- A Gaussian interval has mass at most its length times the maximum
density; the constant is independent of the centre. -/
theorem gaussianIntervalMass (v : ℝ≥0) (hv : 0 < v) (x b : ℝ) :
    gaussianReal 0 v (Icc (x-b) (x+b)) ≤ ENNReal.ofReal (gaussianDensityConstant*(2*b/Real.sqrt v)) := by
  have pv : 0 < (v:ℝ) := hv
  have pdf (y : ℝ) : gaussianPDF 0 v y ≤ ENNReal.ofReal (gaussianDensityConstant / Real.sqrt v) := by
    rw [gaussianPDF_def]
    apply ENNReal.ofReal_le_ofReal
    unfold gaussianPDFReal
    calc
      _ ≤ (Real.sqrt (2*Real.pi*v))⁻¹*1 := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr ?_) (by positivity)
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
      _ ≤ _ := by
        rw [mul_one, Real.sqrt_mul (by positivity : 0 ≤ (2:ℝ)*Real.pi), mul_inv_rev,
          gaussianDensityConstant, div_eq_mul_inv, mul_comm]
  rw [gaussianReal_apply _ hv.ne']
  refine (lintegral_mono pdf).trans_eq ?_
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, ← ENNReal.ofReal_mul (by unfold gaussianDensityConstant; positivity)]
  congr 1
  ring

/-- A centred isotropic Gaussian vector has a uniform small-ball estimate.
The proof bounds the ball by a coordinate box and uses the joint Gaussian
law, derived from all scalar projections. -/
theorem gaussianSmallBall {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → Cell d) (mx : Measurable X)
    (v : ℝ≥0) (hv : 0<v) (x : Cell d) (b : ℝ) (hb : 0≤b)
    (law : ∀ u : Cell d, P.map (fun z => ⟪u,X z⟫_ℝ) =
      gaussianReal 0 (v * ⟨‖u‖^2,sq_nonneg _⟩)) :
    P.real {z | ‖X z-x‖ ≤ b} ≤ (gaussianDensityConstant*(2*b/Real.sqrt v))^d := by
  let c := Real.sqrt (v:ℝ)
  let Y := fun z : Fin d → ℝ => (WithLp.equiv 2 (Fin d → ℝ)).symm (fun j => c*z j)
  let Q := standardNormals (Fin d)
  let R := Measure.pi (fun _ : Fin d => gaussianReal 0 v)
  have my : Measurable Y := (PiLp.continuous_equiv_symm 2 (fun _ : Fin d => ℝ)).measurable.comp
    (measurable_pi_lambda _ (fun j => measurable_const.mul (measurable_pi_apply j)))
  letI : IsProbabilityMeasure (P.map X) := isProbabilityMeasure_map mx.aemeasurable
  letI : IsProbabilityMeasure (Q.map Y) := isProbabilityMeasure_map my.aemeasurable
  have proj (u : Cell d) : Q.map (fun z => ⟪u,Y z⟫_ℝ) = gaussianReal 0 (v*⟨‖u‖^2,sq_nonneg _⟩) := by
    have id (z) : ⟪u,Y z⟫_ℝ = ∑ j, (c*u j)*z j := by
      simp only [Y, EuclideanSpace.inner_eq_star_dotProduct, Equiv.apply_symm_apply, star_trivial,
        WithLp.equiv_pi_apply, dotProduct]
      apply Finset.sum_congr rfl
      intro j _
      change c*z j*u j=(c*u j)*z j
      ring
    simp_rw [id]
    rw [show Q = Measure.pi (fun _ : Fin d => gaussianReal 0 1) from rfl, gaussianLinearForm]
    congr 1
    apply Subtype.ext
    change (∑ j, (c*u j)^2) = (v:ℝ)*‖u‖^2
    have norm : ∑ j, (u j)^2 = ‖u‖^2 := by
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, WithLp.equiv_pi_apply, star_trivial,
        dotProduct, pow_two] using real_inner_self_eq_norm_sq u
    simp_rw [mul_pow, show c^2=(v:ℝ) from Real.sq_sqrt v.2, ← Finset.mul_sum, norm]
  have same : P.map X=Q.map Y := by
    apply vectorLawFromProjections
    intro u
    have m : Measurable (fun w : Cell d => ⟪u,w⟫_ℝ) := (continuous_const.inner continuous_id).measurable
    rw [Measure.map_map m mx, Measure.map_map m my]
    exact (law u).trans (proj u).symm
  let B := fun j : Fin d => Icc (x j-b) (x j+b)
  have mb : ∀ j : Fin d, MeasurableSet (B j) := fun _ => measurableSet_Icc
  let Z := fun (w : Cell d) => WithLp.equiv 2 (Fin d → ℝ) w
  have mz : Measurable Z := (PiLp.continuous_equiv 2 (fun _ : Fin d => ℝ)).measurable
  have scalar : MeasurePreserving (fun y : ℝ => c*y) (gaussianReal 0 1) (gaussianReal 0 v) := by
    refine ⟨measurable_const.mul measurable_id,?_⟩
    rw [gaussianReal_map_const_mul,mul_zero,mul_one]
    congr 1
    exact Subtype.ext (Real.sq_sqrt v.2)
  have coords : (P.map X).map Z=R := by
    rw [same, Measure.map_map mz my]
    exact (measurePreserving_pi _ _ (fun _ : Fin d => scalar)).map_eq
  let box := Set.pi Set.univ B
  have boxM : MeasurableSet box := MeasurableSet.univ_pi mb
  have inc : {z | ‖X z-x‖ ≤ b} ⊆ (fun z => Z (X z)) ⁻¹' box := by
    intro z hz
    apply Set.mem_univ_pi.2
    intro j
    have h := (coordinate_le_norm (X z-x) j).trans hz
    rw [PiLp.sub_apply, abs_le] at h
    change x j-b ≤ X z j ∧ X z j ≤ x j+b
    constructor <;> linarith only [h.1,h.2]
  have eqn : P ((fun z => Z (X z)) ⁻¹' box)=R box := by
    have h := Measure.map_apply (μ:=P) (f:=Z ∘ X) (mz.comp mx) boxM
    rw [← Measure.map_map mz mx, coords] at h
    exact h.symm
  have upper : R box ≤ ENNReal.ofReal ((gaussianDensityConstant*(2*b/c))^d) := by
    change Measure.pi (fun _ : Fin d => gaussianReal 0 v) (Set.pi Set.univ B) ≤ _
    rw [Measure.pi_pi]
    refine (Finset.prod_le_prod' (fun j _ => gaussianIntervalMass v hv (x j) b)).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow (by unfold gaussianDensityConstant; positivity)]
  exact (measureReal_mono inc).trans (by
    rw [Measure.real, eqn]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top upper).trans_eq (ENNReal.toReal_ofReal (by unfold gaussianDensityConstant; positivity)))

/-- Uniform control of the normalization used for the annulus. -/
theorem horizonWhitening {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (sym : Q.IsHermitian)
    (lo : ∀ v : Cell d, (0.9:ℝ)*‖v‖^2 ≤ matrixForm Q v) :
    ∃ (pos : Q.PosDef) (W : Matrix (Fin d) (Fin d) ℝ),
      W=pos.posSemidef.sqrt⁻¹ ∧ W.IsHermitian ∧ W*Q*W=1 ∧
      ∀ v : Cell d, ‖Matrix.toEuclideanLin W v‖ ≤ 2*‖v‖ := by
  have pos : Q.PosDef := ⟨sym, fun x hx => by
    let v := (WithLp.equiv 2 (Fin d → ℝ)).symm x
    have hp : 0<‖v‖ := norm_pos_iff.mpr (by
      intro h
      exact hx ((WithLp.equiv 2 (Fin d → ℝ)).symm.injective h))
    have h : 0<matrixForm Q v := lt_of_lt_of_le (by positivity) (lo v)
    simpa only [matrixForm, star_trivial] using h⟩
  obtain ⟨W, id, _, hW, hwhite⟩ := whiteningMatrix Q pos
  refine ⟨pos,W,id,hW,hwhite,?_⟩
  intro v
  have h := lo (Matrix.toEuclideanLin W v)
  rw [formAfterWhitening Q W hW hwhite] at h
  by_contra! hf
  nlinarith only [h,sq_nonneg ‖v‖,
    mul_pos (sub_pos.mpr hf) (show 0 < ‖Matrix.toEuclideanLin W v‖+2*‖v‖ by
      linarith only [hf,norm_nonneg v])]

/-- Applying the inverse square root of the exact horizon covariance yields
the standard scalar increment laws used by the annulus calculation. -/
theorem normalizedHorizonIncrements {d : ℕ} {I L : Type*} {Ω : Type*}
    [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L] [MeasurableSpace Ω]
    (T : Table (Cell d) I L) (ν : Measure (Rows I L)) [IsProbabilityMeasure ν] (o : I) (N : ℕ)
    (W : Matrix (Fin d) (Fin d) ℝ) (sym : W.IsHermitian) (white : W*horizonMatrix T ν o N*W=1)
    (P : Measure Ω) (B : ℝ → Ω → Cell d)
    (law : ∀ (u : Cell d) (s t : ℝ), 0≤s → 0≤t → P.map (fun z => ⟪u,B t z-B s z⟫_ℝ)=
      gaussianReal 0 (⟨|t-s|,abs_nonneg _⟩*horizonForm T ν o N u)) :
    ∀ (u : Cell d) (s t : ℝ), 0≤s → 0≤t →
      P.map (fun z => ⟪u,Matrix.toEuclideanLin W (B t z)-Matrix.toEuclideanLin W (B s z)⟫_ℝ)=
        gaussianReal 0 (⟨|t-s|,abs_nonneg _⟩*⟨‖u‖^2,sq_nonneg _⟩) := by
  intro u s t hs ht
  have e (z) : ⟪u,Matrix.toEuclideanLin W (B t z)-Matrix.toEuclideanLin W (B s z)⟫_ℝ =
      ⟪Matrix.toEuclideanLin W u,B t z-B s z⟫_ℝ := by
    rw [← map_sub]
    exact whiteningProjection W sym u _
  simp_rw [e]
  rw [law _ s t hs ht]
  congr 2
  apply Subtype.ext
  change (horizonForm T ν o N (Matrix.toEuclideanLin W u):ℝ)=‖u‖^2
  rw [← horizonMatrix_form,formAfterWhitening _ _ sym white]

end ORRW.Theorem11.Coupling

open Filter
open scoped Topology

namespace ORRW.Theorem11.Coupling

/-- The comparison length in the radial argument. -/
noncomputable def annulusTicks (n : ℕ) (r : ℝ) : ℕ := min n ⌈r^(2.01:ℝ)⌉₊

/-- The tracking errors fit inside the enlarged annulus. A late crossing
uses the full r^2.01 comparison, so its Gaussian small-ball term is lower
order than r^(-.01) in every dimension at least four. -/
theorem annulusScales (K c : ℝ) (hc : 0<c) :
    ∃ R : ℝ, 1≤R ∧ ∀ r≥R, ∀ n : ℕ,
      let m := annulusTicks n r
      c*r ≤ (m:ℝ) →
      0<m ∧ (r:ℝ)^(-0.01:ℝ) ≤ 1/10 ∧
      K*r^(0.42:ℝ)+2*(m:ℝ)^(0.49:ℝ) ≤ r*r^(-0.01:ℝ) ∧
      (m:ℝ)^(-15:ℝ) ≤ r^(-0.01:ℝ) ∧
      (m<n → ∀ d : ℕ, 4≤d → (6*r/Real.sqrt (m:ℝ))^d ≤ (6:ℝ)^d*r^(-0.01:ℝ)) := by
  have eventuallySmall (p A k : ℝ) (hp : 0<p) (hk : 0<k) :
      ∀ᶠ r : ℝ in atTop, A*r^(-p) < k := by
    have t := (tendsto_rpow_neg_atTop hp).const_mul A
    rw [mul_zero] at t
    exact t.eventually (gt_mem_nhds hk)
  have hz := eventuallySmall 0.01 1 (1/10) (by norm_num) (by norm_num)
  have he := eventuallySmall 0.57 K (1/2) (by norm_num) (by norm_num)
  have hb := eventuallySmall 0.0051 4 (1/2) (by norm_num) (by norm_num)
  have hf := eventuallySmall 14.99 (c^(-15:ℝ)) 1 (by norm_num) (by norm_num)
  obtain ⟨R, hR⟩ := eventually_atTop.1 ((eventually_ge_atTop (1:ℝ)).and (hz.and (he.and (hb.and hf))))
  refine ⟨max 1 R, le_max_left .., ?_⟩
  intro r hr n m hm
  obtain ⟨r1,zlim,eps,gauss,tiny⟩ := hR r ((le_max_right ..).trans hr)
  have rp : 0<r := zero_lt_one.trans_le r1
  have mp : 0<(m:ℝ) := (mul_pos hc rp).trans_le hm
  have mp' : 0<m := by exact_mod_cast mp
  refine ⟨mp', by simpa only [one_mul] using zlim.le, ?_, ?_, ?_⟩
  · have mcap : (m:ℝ) ≤ 2*r^(2.01:ℝ) := by
      have mm : m ≤ ⌈r^(2.01:ℝ)⌉₊ := min_le_right ..
      have ceil := Nat.ceil_lt_add_one (Real.rpow_nonneg rp.le (2.01:ℝ))
      have p := Real.one_le_rpow r1 (by norm_num : (0:ℝ)≤2.01)
      linarith only [show (m:ℝ) ≤ (⌈r^(2.01:ℝ)⌉₊ : ℕ) by exact_mod_cast mm,ceil,p]
    have error : 2*(m:ℝ)^(0.49:ℝ) ≤ 4*r^(0.9849:ℝ) := by
      have a := Real.rpow_le_rpow mp.le mcap (by norm_num : (0:ℝ)≤0.49)
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (Real.rpow_nonneg rp.le _), ← Real.rpow_mul rp.le] at a
      norm_num1 at a
      have two : (2:ℝ)^(0.49:ℝ) ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by norm_num : (0.49:ℝ)≤1)
      nlinarith only [a,mul_le_mul_of_nonneg_right two (Real.rpow_nonneg rp.le (0.9849:ℝ))]
    have e1 : K*r^(0.42:ℝ) ≤ (1/2)*r^(0.99:ℝ) := by
      have w := mul_le_mul_of_nonneg_right eps.le (Real.rpow_nonneg rp.le (0.99:ℝ))
      rw [mul_assoc, ← Real.rpow_add rp, show (-0.57:ℝ)+0.99=0.42 by norm_num] at w
      exact w
    have e2 : 4*r^(0.9849:ℝ) ≤ (1/2)*r^(0.99:ℝ) := by
      have w := mul_le_mul_of_nonneg_right gauss.le (Real.rpow_nonneg rp.le (0.99:ℝ))
      rw [mul_assoc, ← Real.rpow_add rp, show (-0.0051:ℝ)+0.99=0.9849 by norm_num] at w
      exact w
    have id : r*r^(-0.01:ℝ)=r^(0.99:ℝ) := by
      nth_rw 1 [← Real.rpow_one r]
      rw [← Real.rpow_add rp]
      norm_num
    rw [id]
    linarith only [error,e1,e2]
  · have e := Real.rpow_le_rpow_of_nonpos (mul_pos hc rp) hm (by norm_num : (-15:ℝ)≤0)
    rw [Real.mul_rpow hc.le rp.le] at e
    have t := mul_le_mul_of_nonneg_right tiny.le (Real.rpow_nonneg rp.le (-0.01:ℝ))
    rw [mul_assoc,← Real.rpow_add rp,show (-14.99:ℝ)+(-0.01)= -15 by norm_num] at t
    exact e.trans (by simpa only [one_mul] using t)
  · intro late d hd
    have trim : m=⌈r^(2.01:ℝ)⌉₊ := by
      by_cases h : n ≤ ⌈r^(2.01:ℝ)⌉₊
      · have equ : m=n := min_eq_left h
        omega
      · exact min_eq_right (le_of_not_ge h)
    have l : r^(2.01:ℝ) ≤ (m:ℝ) := by rw [trim]; exact Nat.le_ceil _
    have ls : r^(1.005:ℝ) ≤ Real.sqrt (m:ℝ) := by
      have s := Real.sqrt_le_sqrt l
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul rp.le] at s
      rw [show (2.01:ℝ)*(1/2)=1.005 by norm_num] at s
      exact s
    have upper : 6*r/Real.sqrt (m:ℝ) ≤ 6*r^(-0.005:ℝ) := by
      refine (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos rp _) ls).trans_eq ?_
      rw [mul_div_assoc]
      congr 1
      nth_rw 1 [← Real.rpow_one r]
      rw [← Real.rpow_sub rp]
      norm_num
    have power := pow_le_pow_left₀ (by positivity : 0 ≤ 6*r/Real.sqrt (m:ℝ)) upper d
    rw [mul_pow,← Real.rpow_natCast (r^(-0.005:ℝ)) d,← Real.rpow_mul rp.le] at power
    exact power.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le r1 (by
        have h : (4:ℝ)≤d := by exact_mod_cast hd
        linarith)) (by positivity))

end ORRW.Theorem11.Coupling

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators ENNReal NNReal InnerProductSpace Matrix ProbabilityTheory

namespace ORRW.Theorem11.Coupling

open ProposalArrays PathMaximum

/-- The standard Brownian annulus formula, stated as a probability bound
through a finite time. This is a property of the standard Brownian law alone. -/
def StandardBrownianAnnulusLaw (d : ℕ) (Ω : Type*) [MeasurableSpace Ω] : Prop :=
  ∀ (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ → Ω → Cell d),
    (∀ ω, B 0 ω=0) → (∀ ω, Continuous (fun t => B t ω)) →
    (∀ t, Measurable (B t)) → IndependentIncrements P B →
    (∀ (u : Cell d) (s t : ℝ), 0≤s → 0≤t → P.map (fun ω => ⟪u,B t ω-B s ω⟫_ℝ)=
      gaussianReal 0 (⟨|t-s|,abs_nonneg _⟩*⟨‖u‖^2,sq_nonneg _⟩)) →
    ∀ (x : Cell d) (a b m : ℝ), 0<a → a<‖x‖ → ‖x‖<b → 0≤m →
      P {ω | ∃ t ∈ Icc (0:ℝ) m, ‖x+B t ω‖≤a ∧ ∀ s∈Icc (0:ℝ) t, ‖x+B s ω‖<b} ≤
        ENNReal.ofReal (((b/‖x‖)^(d-2)-1)/((b/a)^(d-2)-1))

/-- A normalized radius is the norm of the centred displacement in the
coordinates chosen for this horizon, divided by the annulus radius. -/
noncomputable def annulusRadius {d : ℕ} (r : ℝ) (x : Cell d) := ‖x‖/r

/-- Given the standard Brownian scale law, the finite-time early crossing
term has the required near-critical bound in every d at least four. -/
theorem earlyAnnulusMass {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ → Ω → Cell d) (hd : 4≤d)
    (std : StandardBrownianAnnulusLaw d Ω)
    (zero : ∀ ω, B 0 ω=0) (cts : ∀ ω, Continuous (fun t => B t ω))
    (mb : ∀ t, Measurable (B t)) (ind : IndependentIncrements P B)
    (inc : ∀ (u : Cell d) (s t : ℝ), 0≤s → 0≤t → P.map (fun ω => ⟪u,B t ω-B s ω⟫_ℝ)=
      gaussianReal 0 (⟨|t-s|,abs_nonneg _⟩*⟨‖u‖^2,sq_nonneg _⟩))
    (x : Cell d) (r m z : ℝ) (rp : 0<r) (hm : 0≤m) (zp : 0≤z) (zs : z≤1/10)
    (hl : 1-z ≤ annulusRadius r x) (hu : annulusRadius r x≤1+z) :
    P {ω | brownianEntry (fun t => annulusRadius r (x+B t ω)) m z} ≤ ENNReal.ofReal (1/5+3*z) := by
  let S := annulusRadius r x
  let A := (1/2:ℝ)+z
  let O := 2+z
  have hS : 0<S := by dsimp [S];linarith only [hl,zs]
  have ha : 0<A := by dsimp [A];linarith
  have hlo : A<S := by dsimp [S,A];linarith [hl,zs]
  have hup : S<O := by dsimp [S,O];linarith [hu]
  have hx : 1≤O/S := (le_div_iff₀ hS).2 (by linarith only [hup])
  have hy : O/S<O/A := div_lt_div_of_pos_left (show 0<O by linarith) ha hlo
  have power : 0<(O/A)^(d-2)-1 := sub_pos.mpr (one_lt_pow₀ (hx.trans_lt hy) (by omega))
  let b := ((O/S)^(d-2)-1)/((O/A)^(d-2)-1)
  have bp : 0≤b := div_nonneg (sub_nonneg.mpr (one_le_pow₀ hx)) power.le
  have hpot := brownianScaleToPotential d hd A S O (O/S) (O/A) b hx hy
    (div_mul_cancel₀ _ hS.ne') (div_mul_cancel₀ _ ha.ne')
    (by dsimp only [b];rw [div_mul_cancel₀ _ power.ne'])
  have perturb := brownianAnnulusPerturbation z S b zp zs hl bp hpot
  have rS : ‖x‖=S*r := (div_mul_cancel₀ _ rp.ne').symm
  have raw := std P B zero cts mb ind inc x (A*r) (O*r) m
    (mul_pos ha rp) (by rw [rS];gcongr) (by rw [rS];gcongr) hm
  rw [rS,mul_div_mul_right _ _ rp.ne',mul_div_mul_right _ _ rp.ne'] at raw
  apply le_trans (measure_mono ?_) (raw.trans (ENNReal.ofReal_le_ofReal perturb))
  intro ω hw
  obtain ⟨t,h0,ht,hinner,houter⟩ := hw
  refine ⟨t,⟨h0,ht⟩,(div_le_iff₀ rp).1 hinner,?_⟩
  intro s hs
  exact (div_lt_iff₀ rp).1 (houter s hs.1 hs.2)

end ORRW.Theorem11.Coupling

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators ENNReal NNReal InnerProductSpace Matrix ProbabilityTheory

namespace ORRW.Theorem11.Coupling

open ProposalArrays PathMaximum

/-- The coefficients of the linear interpolation at a nonnegative time. -/
theorem tickCoefficients {t : ℝ} (ht : 0≤t) :
    0≤t-(⌊t⌋₊:ℝ) ∧ t-(⌊t⌋₊:ℝ)≤1 :=
  ⟨sub_nonneg.mpr (Nat.floor_le ht),by linarith only [Nat.lt_floor_add_one t]⟩

theorem proposalPath_atTick {d : ℕ} {I L : Type*} (T : Table (Cell d) I L) (i : I)
    {M : ℕ} (w : Fin M → Rows I L) (j : ℕ) :
    proposalPath T i w j = pos T i (List.ofFn w) j := by
  simp [proposalPath]

theorem proposalPath_shift {d : ℕ} {I L : Type*} (T : Table (Cell d) I L) (i : I)
    {M : ℕ} (w : Fin M → Rows I L) (k : ℕ) {t : ℝ} (ht : 0≤t) :
    let j := ⌊t⌋₊
    let θ := t-(j:ℝ)
    proposalPath T i w (k+t) =
      (1-θ) • proposalPath T i w (k+j : ℕ) + θ • proposalPath T i w (k+(j+1) : ℕ) := by
  simp only [proposalPath_atTick]
  have eqn : ⌊(k:ℝ)+t⌋₊ = k+⌊t⌋₊ := by rw [add_comm,Nat.floor_add_natCast ht,Nat.add_comm]
  unfold proposalPath
  simp only [eqn, Nat.cast_add, Nat.add_assoc]
  have shift : (k:ℝ)+t-((k:ℝ)+⌊t⌋₊)=t-⌊t⌋₊ := by ring
  rw [shift]

/-- Any ball constraint at the two integer endpoints gives the same ball
constraint throughout the interpolating segment. At an integer time, only
that one tick is needed. -/
theorem convexTickNorm {d : ℕ} (f : ℕ → Cell d) {t R : ℝ}
    (ht : 0≤t) (h : ∀ j, ⌊t⌋₊ ≤ j → j≤⌈t⌉₊ → ‖f j‖ ≤ R) :
    ‖(1-(t-(⌊t⌋₊:ℝ))) • f ⌊t⌋₊ + (t-(⌊t⌋₊:ℝ)) • f (⌊t⌋₊+1)‖ ≤ R := by
  let j := ⌊t⌋₊
  obtain ⟨theta0,theta1⟩ := tickCoefficients ht
  have jc : j ≤ ⌈t⌉₊ := Nat.floor_le_ceil _
  by_cases atInt : t=(j:ℝ)
  · rw [atInt]
    simpa using h j le_rfl jc
  · have jt : (j:ℝ)<t := lt_of_le_of_ne (Nat.floor_le ht) (Ne.symm atInt)
    have ju : j+1 ≤ ⌈t⌉₊ := by
      exact Nat.succ_le_of_lt (Nat.lt_ceil.mpr jt)
    refine (norm_add_le ..).trans ?_
    simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr theta1),abs_of_nonneg theta0]
    calc
      _ ≤ (1-(t-(j:ℝ)))*R+(t-(j:ℝ))*R := by
        exact add_le_add (mul_le_mul_of_nonneg_left (h j le_rfl jc) (sub_nonneg.mpr theta1))
          (mul_le_mul_of_nonneg_left (h (j+1) (Nat.le_succ j) ju) theta0)
      _ = _ := by ring

/-- A crossing witnessed at integer ticks. The crossing tick is strictly
before killing, and the outer boundary must be avoided through that tick. -/
def inwardAtTicks (X : ℝ → ℝ) (kill : ℕ) (T inner outer : ℝ) : Prop :=
  ∃ j : ℕ, (j:ℝ)≤T ∧ j<kill ∧ X j ≤ inner ∧ ∀ l≤j, X (l:ℕ)<outer

/-- An annulus comparison at integer crossings uses pre-killing information
only through the ceiling of each comparison time. -/
theorem earlyOrLateAtTicks (X B : ℝ → ℝ) (kill m : ℕ) (T z : ℝ)
    (within : ∀ t, 0≤t → t≤(m:ℝ) → ⌈t⌉₊<kill → B t≤X t+z)
    (outside : ∀ j : ℕ, (∀ l≤j, X (l:ℕ)<2) → ∀ s ∈ Icc (0:ℝ) (j:ℝ), X s<2)
    (hit : inwardAtTicks X kill T (1/2) 2) :
    brownianEntry B m z ∨ ((m:ℝ)<T ∧ B m<2+z) := by
  obtain ⟨j,hj,hkill,hin,hout⟩ := hit
  by_cases jm : j≤m
  · left
    have jt : (j:ℝ) ≤ (m:ℝ) := by exact_mod_cast jm
    have bound := within j (Nat.cast_nonneg j) jt (by simpa using hkill)
    refine ⟨j,Nat.cast_nonneg j,jt,bound.trans (add_le_add_right hin z),?_⟩
    intro s h0 hs
    have ceil : ⌈s⌉₊≤j := Nat.ceil_le.mpr hs
    exact (within s h0 (hs.trans jt) (ceil.trans_lt hkill)).trans_lt
      (add_lt_add_right (outside j hout s ⟨h0,hs⟩) z)
  · right
    have mj : (m:ℝ)<(j:ℝ) := by exact_mod_cast (lt_of_not_ge jm)
    exact ⟨mj.trans_le hj,(within m (Nat.cast_nonneg m) le_rfl (by simpa using (lt_of_not_ge jm).trans hkill)).trans_lt
      (add_lt_add_right (hout m (lt_of_not_ge jm).le) z)⟩

end ORRW.Theorem11.Coupling

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators ENNReal NNReal InnerProductSpace Matrix ProbabilityTheory

namespace ORRW.Theorem11.Coupling

open ProposalArrays PathMaximum

/-- The actual marked proposal path in the annulus coordinates. Time is
elapsed from the observed stopping tick. -/
noncomputable def stoppedRadius {d : ℕ} {I L : Type*} (T : Table (Cell d) I L) (i : I)
    (W : Matrix (Fin d) (Fin d) ℝ) (x : Cell d) (r : ℝ) (k : ℕ)
    {M : ℕ} (w : Fin M → Rows I L) (t : ℝ) : ℝ :=
  annulusRadius r (Matrix.toEuclideanLin W (proposalPath T i w (k+t)-x))

universe uBM

set_option maxHeartbeats 1400000 in
/-- Conditional annulus estimate at an observed stopping history. The
actual path retains its marks. The pathwise tracking input is the recorded
comparison or global splice until killing, and the scale-function input
concerns standard Brownian motion only. -/
theorem stoppedAnnulusCrossing {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L]
    [Fintype F] [MeasurableSpace L] [MeasurableSingletonClass L]
    {T : Table (Cell d) I L} (G : Geometry F T) (hd : 4≤d)
    (K c : ℝ) (hc : 0<c) :
    ∃ R : ℝ, 1≤R ∧ ∀ (r : ℝ), R≤r →
      ∀ (n : ℕ) (a : ℝ≥0∞) (ha : a≤1), 2⁻¹≤a → Splices T (tickLaw I L a ha) n →
      let m := annulusTicks n r
      let ν := tickLaw I L a ha
      let Q := horizonMatrix T ν G.root n
      let J := Fin n → Rows I L
      c*r ≤ (m:ℝ) →
      (∀ u : Cell d, (0.9:ℝ)*‖u‖^2 ≤ matrixForm Q u) →
      ∀ (W : Matrix (Fin d) (Fin d) ℝ), W.IsHermitian → W*Q*W=1 →
      ∀ (M : ℕ) (stop : (Fin M → Rows I L) → ℕ), ProposalStoppingRule stop →
      ∀ (w₀ : Fin M → Rows I L) (fit : stop w₀ + m ≤ M) (i : I) (x : Cell d)
          (elapsed : ℝ), elapsed ≤ n → ∀ (kill : (Fin M → Rows I L) → ℕ),
        let E := stoppedProposalHistory stop ⁻¹' {stoppedProposalHistory stop w₀}
        let H := ProbabilityTheory.cond (words ν M) E
        let read := proposalSuffix (stop w₀) m fit
        let state := run T (0,i,∅) ((List.ofFn w₀).take (stop w₀))
        let z := r^(-0.01:ℝ)
        let init := Matrix.toEuclideanLin W (state.1-x)
        let X := stoppedRadius T i W x r (stop w₀)
        (words ν M) E ≠ 0 →
        1-z≤annulusRadius r init → annulusRadius r init≤1+z →
        (∀ w∈E, ∀ j≤m, j<kill w →
          ‖Matrix.toEuclideanLin W
             (state.1+proposalPath T state.2.1 (read w) j-proposalPath T i w (stop w₀+j : ℕ))‖ ≤ K*r^(0.42:ℝ)) →
        ∀ (Ω : Type uBM) [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] (P : Measure Ω)
          [IsProbabilityMeasure P] (U : ℝ → Ω → J → ℝ),
          (∀ ω, U 0 ω=0) → (∀ ω j, Continuous (fun t => U t ω j)) → (∀ t, Measurable (U t)) →
          IndependentIncrements P U →
          (∀ s t : ℝ, 0≤s → 0≤t → P.map (fun ω => U t ω-U s ω)=
            (standardNormals J).map (fun w => Real.sqrt |t-s| • w)) →
          StandardBrownianAnnulusLaw d
            ((((Fin (gridCount m) → Cell d × Cell d) × (Fin m → Rows I L)) × Ω) × (Fin M → Rows I L)) →
          H {w | inwardAtTicks (X w) (kill w) elapsed (1/2) 2} ≤
            ENNReal.ofReal (1/5+(4+(6*gaussianDensityConstant)^d)*z) := by
  classical
  obtain ⟨m₀,couple⟩ := stoppedBrownianCoupling.{uBM, _, _, _} (I := I) (L := L) (F := F) G
  obtain ⟨R,hr,scales⟩ := annulusScales K c hc
  refine ⟨max R ((m₀:ℝ)/c),hr.trans (le_max_left ..),?_⟩
  intro r rlim n a ha weak splice m ν Q J mlower lo W ws white M stop hs w₀ fit i x elapsed endTime kill
    E H read state z init X atom lower upper track Ω _ _ _ P _ U zero cont obs ind law std
  have rn : R≤r := (le_max_left ..).trans rlim
  have r1 : 1≤r := hr.trans rn
  have rp : 0<r := zero_lt_one.trans_le r1
  have mr : (m₀:ℝ)≤(m:ℝ) := by
    have h := (div_le_iff₀ hc).1 ((le_max_right ..).trans rlim)
    exact (show (m₀:ℝ)≤c*r by simpa [mul_comm] using h).trans mlower
  have hm₀ : m₀≤m := by exact_mod_cast mr
  have mn : m≤n := min_le_left ..
  obtain ⟨mp,zs,errors,rare,late⟩ := scales r rn n mlower
  change 0<m at mp
  change z≤1/10 at zs
  change K*r^(0.42:ℝ)+2*(m:ℝ)^(0.49:ℝ)≤r*z at errors
  have zp : 0≤z := Real.rpow_nonneg rp.le _
  letI : IsProbabilityMeasure H := cond_isProbabilityMeasure atom
  obtain ⟨τ,prob,actual,ref,support,Bzero,Bcts,Bobs,Bind,Binc,Berror⟩ :=
    couple m hm₀ a ha weak n mn splice M stop hs w₀ fit i atom Ω P U zero cont obs ind law
  letI : IsProbabilityMeasure τ := prob
  let Z := ((((Fin (gridCount m) → Cell d × Cell d) × (Fin m → Rows I L)) × Ω) × (Fin M → Rows I L))
  let B (t : ℝ) (ω : Z) := weightedPath (words ν n) (centeredWord T ν G.root n) U t ω.1.2
  let D (t : ℝ) (ω : Z) := Matrix.toEuclideanLin W (B t ω)
  let Bᵣ (ω : Z) (t : ℝ) := annulusRadius r (init+D t ω)
  let bad := {ω | ∃ t ∈ Icc (0:ℝ) (m:ℝ),
    (m:ℝ)^(0.49:ℝ) < ‖proposalPath T state.2.1 (read ω.2) t-B t ω‖}
  let C := (6*gaussianDensityConstant)^d
  have cp : 0≤C := by dsimp [C,gaussianDensityConstant];positivity
  let A := fun (ω : Z) => X ω.2
  let stop' := fun (ω : Z) => kill ω.2
  have hlow : ∀ v : Cell d, ‖Matrix.toEuclideanLin W v‖≤2*‖v‖ := by
    intro v
    have h := lo (Matrix.toEuclideanLin W v)
    rw [formAfterWhitening Q W ws white] at h
    by_contra! hh
    nlinarith only [h,sq_nonneg ‖v‖,mul_pos (sub_pos.mpr hh) (show 0 < ‖Matrix.toEuclideanLin W v‖+2*‖v‖ by
      linarith only [hh,norm_nonneg v])]
  have Dzero (ω) : D 0 ω=0 := by
    have h : B 0 ω=0 := Bzero ω
    change Matrix.toEuclideanLin W (B 0 ω)=0
    rw [h,map_zero]
  let Lw := (Matrix.toEuclideanLin W).toContinuousLinearMap
  have Dobs (t : ℝ) : Measurable (D t) := Lw.continuous.measurable.comp (Bobs t)
  have Dcts ω : Continuous (fun t => D t ω) := Lw.continuous.comp (Bcts ω)
  have Dind : IndependentIncrements τ D := by
    intro j t mono non
    have h := (Bind j t mono non).comp (fun _ => Lw) (fun _ => Lw.continuous.measurable)
    simpa only [Function.comp_def, map_sub] using h
  have Dinc := normalizedHorizonIncrements T ν G.root n W ws white τ B Binc
  have close : ∀ᵐ ω ∂τ, ω∉bad → ∀ t, 0≤t → t≤(m:ℝ) → ⌈t⌉₊<stop' ω → Bᵣ ω t ≤ A ω t+z := by
    filter_upwards [support] with ω history hn t t0 tm ts
    let fresh := proposalPath T state.2.1 (read ω.2) t
    have near : ‖fresh-B t ω‖ ≤ (m:ℝ)^(0.49:ℝ) := le_of_not_gt (fun hf => hn ⟨t,⟨t0,tm⟩,hf⟩)
    let original := Matrix.toEuclideanLin W (proposalPath T i ω.2 (stop w₀+t)-x)
    let fdist := Matrix.toEuclideanLin W (state.1+fresh-proposalPath T i ω.2 (stop w₀+t))
    let bdist := Matrix.toEuclideanLin W (B t ω-fresh)
    have bd : ‖bdist‖≤2*(m:ℝ)^(0.49:ℝ) := by
      refine (hlow _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      rwa [norm_sub_rev]
    have id : init+D t ω=(original+fdist)+bdist := by
      dsimp only [D,init,original,fdist,bdist]
      simp only [map_add,map_sub]
      abel
    let f := fun j : ℕ => Matrix.toEuclideanLin W
      (state.1+proposalPath T state.2.1 (read ω.2) j-proposalPath T i ω.2 (stop w₀+j : ℕ))
    have interpolation : fdist =
        (1-(t-(⌊t⌋₊:ℝ))) • f ⌊t⌋₊ + (t-(⌊t⌋₊:ℝ)) • f (⌊t⌋₊+1) := by
      dsimp only [fdist, fresh, f]
      have shift := proposalPath_shift T state.2.1 (read ω.2) 0 t0
      simp only [Nat.cast_zero,zero_add] at shift
      rw [shift, proposalPath_shift T i ω.2 (stop w₀) t0]
      simp only [zero_add, smul_sub, smul_add, map_add, map_sub, map_smul]
      nth_rw 1 [← show (1-(t-(⌊t⌋₊:ℝ))) • Matrix.toEuclideanLin W state.1 +
          (t-(⌊t⌋₊:ℝ)) • Matrix.toEuclideanLin W state.1 = Matrix.toEuclideanLin W state.1 by
        rw [← add_smul,sub_add_cancel,one_smul]]
      abel
    have old : ‖fdist‖ ≤ K*r^(0.42:ℝ) := by
      rw [interpolation]
      apply convexTickNorm f t0
      intro j _ hj
      exact track ω.2 history j (hj.trans (Nat.ceil_le.mpr tm)) (hj.trans_lt ts)
    have h := (norm_add_le (original+fdist) bdist).trans (add_le_add_right (norm_add_le original fdist) _)
    change (‖init+D t ω‖/r) ≤ ‖original‖/r+z
    rw [div_le_iff₀ rp, add_mul,div_mul_cancel₀ _ rp.ne', id]
    rw [mul_comm z r]
    linarith only [bd,h,old,errors]
  have outside (ω : Z) (j : ℕ) (h : ∀ l≤j, A ω (l:ℕ)<2)
      (t : ℝ) (ht : t∈Icc (0:ℝ) (j:ℝ)) : A ω t<2 := by
    let f := fun l : ℕ => Matrix.toEuclideanLin W (proposalPath T i ω.2 (stop w₀+l : ℕ)-x)
    let l := ⌊t⌋₊
    let u := ⌈t⌉₊
    let θ := t-(l:ℝ)
    have uj : u≤j := Nat.ceil_le.mpr ht.2
    have lu : l≤u := Nat.floor_le_ceil _
    have interval (v : ℕ) (vlo : l≤v) (vhi : v≤u) : v=l ∨ v=u := by
      have h := Nat.ceil_le_floor_add_one t
      change u≤l+1 at h
      omega
    have inner (v : ℕ) (hv : v≤j) : ‖f v‖<2*r := by
      have h' := (div_lt_iff₀ rp).1 (h v hv)
      simpa only [A,X,stoppedRadius,annulusRadius,f,Nat.cast_add] using h'
    have bound := convexTickNorm f ht.1
      (R := max ‖f l‖ ‖f u‖) (fun v vlo vhi => by
        rcases interval v vlo vhi with h' | h' <;> rw [h']
        · exact le_max_left ..
        · exact le_max_right ..)
    have interp : Matrix.toEuclideanLin W (proposalPath T i ω.2 (stop w₀+t)-x) =
        (1-θ) • f l + θ • f (l+1) := by
      dsimp only [f,l,θ]
      rw [proposalPath_shift T i ω.2 (stop w₀) ht.1]
      simp only [map_sub,map_add,map_smul,smul_sub]
      nth_rw 1 [← show (1-(t-(⌊t⌋₊:ℝ))) • Matrix.toEuclideanLin W x +
          (t-(⌊t⌋₊:ℝ)) • Matrix.toEuclideanLin W x = Matrix.toEuclideanLin W x by
        rw [← add_smul,sub_add_cancel,one_smul]]
      abel
    apply (div_lt_iff₀ rp).2
    rw [interp]
    exact bound.trans_lt (max_lt (inner l (lu.trans uj)) (inner u uj))
  have badMass : τ bad ≤ ENNReal.ofReal (1*z) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), one_mul]
    exact ENNReal.ofReal_le_ofReal (Berror.trans rare)
  have early := earlyAnnulusMass τ D hd std Dzero Dcts Dobs Dind Dinc init r m z rp (Nat.cast_nonneg m) zp zs lower upper
  have tail : τ {ω | (m:ℝ)<elapsed ∧ Bᵣ ω m<2+z} ≤ ENNReal.ofReal (C*z) := by
    by_cases late' : (m:ℝ)<elapsed
    · have mln : m<n := by exact_mod_cast late'.trans_le endTime
      have li := late mln d hd
      let variance : ℝ≥0 := ⟨m,Nat.cast_nonneg _⟩
      have vp : 0<variance := by
        change (0:ℝ)<(m:ℝ)
        exact_mod_cast mp
      have g : ∀ u : Cell d, τ.map (fun ω => ⟪u,D m ω⟫_ℝ)=
          gaussianReal 0 (variance*⟨‖u‖^2,sq_nonneg _⟩) := by
        intro u
        have inc' := Dinc u 0 m le_rfl (Nat.cast_nonneg m)
        change τ.map (fun ω => ⟪u,D m ω-D 0 ω⟫_ℝ) =
          gaussianReal 0 (⟨|(m:ℝ)-0|,abs_nonneg _⟩*⟨‖u‖^2,sq_nonneg _⟩) at inc'
        have eqv : (⟨|(m:ℝ)-0|,abs_nonneg _⟩ : ℝ≥0)=variance := by
          apply Subtype.ext
          simp [variance]
        rw [eqv] at inc'
        simpa only [Dzero,sub_zero] using inc'
      have small := gaussianSmallBall τ (D m) (Dobs m) variance vp (-init) (3*r) (by positivity) g
      have inball : {ω | (m:ℝ)<elapsed ∧ Bᵣ ω m<2+z} ⊆ {ω | ‖D m ω-(-init)‖≤3*r} := by
        intro ω h
        have e := (div_lt_iff₀ rp).1 h.2
        have p := mul_le_mul_of_nonneg_right (show 2+z ≤ 3 by linarith only [zs]) rp.le
        change ‖D m ω-(-init)‖≤3*r
        rw [sub_neg_eq_add,add_comm]
        exact e.le.trans p
      have cost : (gaussianDensityConstant*(2*(3*r)/Real.sqrt (m:ℝ)))^d ≤ C*z := by
        rw [show (gaussianDensityConstant*(2*(3*r)/Real.sqrt (m:ℝ)))^d =
            gaussianDensityConstant^d*(6*r/Real.sqrt (m:ℝ))^d by rw [mul_pow];congr 2;ring]
        refine (mul_le_mul_of_nonneg_left li (pow_nonneg (by unfold gaussianDensityConstant;positivity) _)).trans_eq ?_
        dsimp only [C]
        rw [mul_pow]
        ring
      refine (measure_mono inball).trans ?_
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal (small.trans cost)
    · have e : {ω | (m:ℝ)<elapsed ∧ Bᵣ ω m<2+z}=∅ := by ext ω;simp [late']
      rw [e,measure_empty]
      exact bot_le
  let first := {ω | brownianEntry (Bᵣ ω) m z}
  let last := {ω | (m:ℝ)<elapsed ∧ Bᵣ ω m<2+z}
  let exceptions : Set Z := bad ∪ (first ∪ last)
  have cover : {ω | inwardAtTicks (A ω) (stop' ω) elapsed (1/2) 2} ≤ᵐ[τ] exceptions := by
    filter_upwards [close] with ω close' hit
    by_cases bad' : ω∈bad
    · exact Or.inl bad'
    · exact Or.inr (earlyOrLateAtTicks (A ω) (Bᵣ ω) (stop' ω) m elapsed z
        (close' bad') (outside ω) hit)
  have result : τ {ω | inwardAtTicks (A ω) (stop' ω) elapsed (1/2) 2} ≤
      ENNReal.ofReal (1/5+(4+C)*z) := by
    calc
      _ ≤ τ exceptions := measure_mono_ae cover
      _ ≤ τ bad + (τ first + τ last) :=
        (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
      _ ≤ _ := add_le_add badMass (add_le_add early tail)
      _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  have measurable : MeasurableSet {w | inwardAtTicks (X w) (kill w) elapsed (1/2) 2} :=
    (Set.to_countable _).measurableSet
  have project : MeasurePreserving Prod.snd τ H := actual
  rw [← project.map_eq, Measure.map_apply project.measurable measurable]
  simpa only [A,stop'] using result

#print axioms stoppedSuffixLaw
#print axioms condDistribHistoryAtom
#print axioms horizonWhitening
#print axioms gaussianSmallBall
#print axioms stoppedBrownianCoupling
#print axioms stoppedAnnulusCrossing

end ORRW.Theorem11.Coupling
