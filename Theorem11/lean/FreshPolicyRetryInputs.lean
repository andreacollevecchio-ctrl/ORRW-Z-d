import FreshLatticePacking
import FreshChildPolicyLaw

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerWindowPredicates ORRW.ChildRestriction
open ORRW.Theorem11.Occupation
variable {d : ℕ} {I L : Type*}
local notation "Row" => Rows I L

noncomputable def latticeCoverConstant (e : Cell d ≃L[ℝ] Cell d) (J : ℝ) : ℝ :=
  (1+2*J/(1+‖e.symm.toContinuousLinearMap‖)⁻¹)^d

private theorem many_centres_cost (C J Cv P Pc : ℝ) (C0 : 0≤C) (J0 : 0≤J) (hCv : 0<Cv)
    (hP : P+2*(d:ℝ)+1≤Pc) :
    ∀ᶠ m : ℕ in atTop, let b := freshB m
      FreshLarge Cv 1 m ∧ (freshh b:ℝ)*J ≤ b ∧
      C*((m:ℝ)+1)^d*(b:ℝ)^(-Pc) ≤ (b:ℝ)^(-P) := by
  have growth := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.96)).eventually (eventually_ge_atTop (2*J))
  obtain ⟨R,hR⟩ := eventually_atTop.1 growth
  filter_upwards [fresh_large_eventually Cv hCv 1, eventually_ge_atTop 1600,
    eventually_freshB_ge ⌈max R (C*1601^d)⌉₊] with m large m0 enough
  let b := (freshB m : ℝ)
  have big : max R (C*1601^d) ≤ b := (Nat.le_ceil _).trans (Nat.cast_le.mpr enough)
  have hb : 1≤b := by dsimp [b]; exact_mod_cast large.2.2.1
  have hb0 : 0<b := by linarith
  have hsmall : (freshh (freshB m):ℝ)*J ≤ b := by
    have hceil := ORRW.ParentWindowTiling.ceil_rpow_le hb (by norm_num : (0:ℝ)≤0.04)
    have hg := hR b ((le_max_left _ _).trans big)
    have eq : b^(0.04:ℝ)*b^(0.96:ℝ)=b := by rw [← Real.rpow_add hb0]; norm_num
    have a := mul_le_mul_of_nonneg_right hceil J0
    have bnd := mul_le_mul_of_nonneg_left hg (Real.rpow_nonneg hb0.le (0.04:ℝ))
    change (freshh (freshB m):ℝ)*J ≤ _ at a
    nlinarith only [a,bnd,eq]
  refine ⟨large,hsmall,?_⟩
  have msmall := freshB_sq_ge m0
  change (m:ℝ)/1600≤b^2 at msmall
  have time : (m:ℝ)+1≤1601*b^2 := by nlinarith [sq_nonneg (b-1)]
  have cb := (le_max_right R (C*1601^d)).trans big
  have hd := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) time d) C0
  rw [mul_pow,←mul_assoc] at hd
  have cover := hd.trans (mul_le_mul_of_nonneg_right cb (by positivity))
  have exp_eq : b*(b^2)^d*b^(-Pc) = b^((1:ℝ)+2*(d:ℝ)-Pc) := by
    rw [Real.rpow_sub hb0,Real.rpow_add hb0,Real.rpow_one,Real.rpow_mul hb0.le,Real.rpow_neg hb0.le]
    norm_cast
  exact (mul_le_mul_of_nonneg_right cover (Real.rpow_nonneg hb0.le _)).trans
    (exp_eq.le.trans (Real.rpow_le_rpow_of_exponent_le hb (by linarith)))

/-- D at a reachable lattice centre, in its deterministic child-policy form. The record
counts the initial state and all m subsequent states. Hence its policy budget is m+1. -/
def FreshChildEstimate (T : Table (Cell d) I L) (i : I) [MeasurableSpace L]
    (ν : Measure Row) (m : ℕ) (c : Cell d) (C : Conc (Cell d)) (Pc : ℝ) : Prop :=
  let M := freshSetup T (Metric.closedBall c (4*(freshB m:ℝ)))
  let fl := flConc C (I := I)
  let cp := cpConc C (I := I)
  ∀ policy : ChildPolicy (childTest M (recTest (fun xs => fl xs ∧ ¬cp xs)) (recTest cp))
    (m+1) ((0,i,∅),[]), (iid ν (m+1)).real {w | childPolicyFails policy w} ≤ (freshB m:ℝ)^(-Pc)

/-- The existential premise for the local retry theorem, from D on child policies.
All child centres queried by this proof are themselves reachable lattice cells. -/
theorem fresh_premise_of_child_policies [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L]
    [MeasurableSingletonClass L] {T : Table (Cell d) I L} (e : Cell d ≃L[ℝ] Cell d)
    (lat : TableInLattice T e) (J : ℝ) (J0 : 0≤J) (step : ∀ r z, ‖(tick T r z).1-z.1‖≤J)
    (Cv Pc P : ℝ) (hCv : 0<Cv) (hP : P+2*(d:ℝ)+1≤Pc) :
    ∀ᶠ m : ℕ in atTop, ∀ (ν : Measure Row) [IsProbabilityMeasure ν] (i : I) (K : ℝ)
      (Cf : Cell d → Conc (Cell d)), (∀ c,(Cf c).S.u=c) → (∀ c,(Cf c).S.R=(freshB m:ℝ)) →
      (∀ c,(Cf c).S.h=freshh (freshB m)) → (∀ c,(Cf c).rho=1/100) →
      (∀ c,(Cf c).K+1≤K) → (∀ c,(3/4:ℝ)≤(Cf c).S.p) →
      (∀ c,(Cf c).M=visitCap Cv (freshB m)) →
      (∀ c∈reachableCentres T i m, FreshChildEstimate T i ν m c (Cf c) Pc) →
      ∃ U : Finset (Cell d), (U.card:ℝ) ≤ latticeCoverConstant e J*((m:ℝ)+1)^d ∧
        (∀ v : Fin m → Row, ∀ t≤m, pos T i (List.ofFn v) t∈U) ∧
        (∀ u∈U, (iid ν m).real (freshCentreBad T i K m u) ≤ (freshB m:ℝ)^(-P)) := by
  have nonneg : 0≤latticeCoverConstant e J := by unfold latticeCoverConstant; positivity
  filter_upwards [many_centres_cost (d := d) _ J Cv P Pc nonneg J0 hCv hP] with m good
  intro ν _ i K Cf hu hR hh hρ hK hp hM policy
  let U := reachableCentres T i m
  let μ := iid ν m
  let bad (c : Cell d) := {v | BeforeCapFail (flConc (Cf c)) (cpConc (Cf c))
    (restrictedFreshRecord T i m v c)}
  obtain ⟨large,buffer,cost⟩ := good
  have card := transformed_centres_card T e lat J J0 step i m
  refine ⟨U,card,fun v _ ht => pos_mem_reachable T i m v ht,?_⟩
  intro u _
  have incl : freshCentreBad T i K m u ⊆ ⋃ c ∈ U, bad c := by
    intro v h
    obtain ⟨s,sm,hit⟩ := fresh_bad_in_child i K m J J0 step buffer Cf hu hR hh hρ hK hp
      (fun c => (hM c).symm ▸ large.1) large.2.2.1 large.2.2.2 u v h
    exact Set.mem_iUnion₂.mpr ⟨_,pos_mem_reachable T i m v sm,hit⟩
  have each (c) (hc : c∈U) : μ.real (bad c) ≤ (freshB m:ℝ)^(-Pc) :=
    fresh_child_policy_bound ν T i m c (Cf c) _ (by positivity) (policy c hc)
  exact (measureReal_mono incl).trans ((fresh_window_failure μ U bad _ each).trans
    ((mul_le_mul_of_nonneg_right card (by positivity)).trans cost))

/-- A choice of fresh-window exponent compatible with both the lattice union and
the strict exponent required by the recorded comparison budget. -/
theorem fresh_exponent_room (hd : 1≤d) :
    2*(1000+(d:ℝ)) < 2*(1000+(d:ℝ))+1 ∧
    (2*(1000+(d:ℝ))+1)+2*(d:ℝ)+1 ≤ Pstar d := by
  have h : (1:ℝ)≤d := by exact_mod_cast hd
  have hd4 : (d:ℝ) ≤ (d:ℝ)^4 := by simpa using
    (pow_le_pow_right₀ h (by decide : 1≤4))
  unfold Pstar
  constructor <;> linarith

/-- The full local inputs to the recorded comparison for m=b². The deterministic child-policy
induction hypothesis and the strictly earlier Green horizon now suffice for the two clauses. -/
theorem recorded_inputs_of_child_policies {F : Type*} [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L] {T : Table (Cell d) I L} (G : Geometry F T)
    (e : Cell d ≃L[ℝ] Cell d) (lat : TableInLattice T e) (J : ℝ) (J0 : 0≤J)
    (step : ∀ row z, ‖(tick T row z).1-z.1‖ ≤ J)
    (Cv Pc P : ℝ) (hCv : 0<Cv) (hP : P+2*(d:ℝ)+1≤Pc)
    (noLoop : ∀ i l,T i l ≠ some (0,i))
    (holdHalf : ∀ i,(1/2:ℝ) ≤ ((PMF.uniformOfFintype L).toMeasure).real {l | T i l=none})
    (h : ℕ) (height : ∀ i,G.parent^[h] i=G.root) :
    ∀ᶠ b : ℕ in atTop, ∀ (a : ℝ≥0∞) (ha : a≤1), 2⁻¹≤a → ∀ (i : I) (x : Cell d) (cap : ℕ)
      (B K C α : ℝ) (p : List Row), 0≤C → GreenBound T a ha C (b^2-1) →
      1≤Real.log (b^2:ℕ) → 2*(1-a.toReal)*C*(3*(1+J)^2)^h*(B+K+3)≤α →
      let m := b^2
      let s := recordedState T i p p.length
      let ν := tickLaw I L a ha
      let c := ((((Fintype.card L : ℝ≥0∞)⁻¹*(2:ℝ≥0∞)⁻¹)^Fintype.card I)^h).toReal
      ∀ Cf : Cell d → Conc (Cell d), (∀ u,(Cf u).S.u=u) → (∀ u,(Cf u).S.R=(freshB m:ℝ)) →
      (∀ u,(Cf u).S.h=freshh (freshB m)) → (∀ u,(Cf u).rho=1/100) →
      (∀ u,(Cf u).K+1≤K) → (∀ u,(3/4:ℝ)≤(Cf u).S.p) →
      (∀ u,(Cf u).M=visitCap Cv (freshB m)) →
      (∀ u ∈ reachableCentres T s.2.1 m, FreshChildEstimate T s.2.1 ν m u (Cf u) Pc) →
      RecordedLocalInputs T i ν x B K (latticeCoverConstant e J) P c α h G.label cap b p := by
  have sq : Tendsto (fun b : ℕ => b^2) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [sq.eventually (fresh_premise_of_child_policies e lat J J0 step Cv Pc P hCv hP)] with b fresh
  intro a ha weak i x cap B K C α p C0 Gr big small m s ν c Cf hu hR hh hρ hK hp hM policy
  apply recorded_inputs_of_previous_green G noLoop a ha weak holdHalf h height J J0 step i x b cap B K C α
    (latticeCoverConstant e J) P C0 p Gr big small
  exact fresh ν s.2.1 K Cf hu hR hh hρ hK hp hM policy

#print axioms fresh_exponent_room
#print axioms recorded_inputs_of_child_policies
#print axioms fresh_premise_of_child_policies
end ORRW.Theorem11.Coupling
