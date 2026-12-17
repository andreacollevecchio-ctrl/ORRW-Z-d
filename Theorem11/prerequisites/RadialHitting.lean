import StoppedAnnulusComparison

open scoped BigOperators
open Finset

namespace ORRW.Theorem11.Coupling

noncomputable def radialPotential (K r : ℝ) : ℝ :=
  r⁻¹ ^ 2 * (1-K*r^(-0.01:ℝ))

noncomputable def labelRadius (s : ℝ) (j : ℕ) : ℝ := s*2^j

noncomputable def labelValue (s K : ℝ) : Option ℕ → ℝ
  | none => 0
  | some j => radialPotential K (labelRadius s j)

theorem labelRadius_pos {s : ℝ} (hs : 0<s) (j : ℕ) : 0<labelRadius s j := by
  unfold labelRadius
  positivity

theorem labelRadius_mono {s : ℝ} (hs : 0≤s) : Monotone (labelRadius s) := by
  intro j k hj
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj) hs

theorem labelRadius_succ (s : ℝ) (k : ℕ) : labelRadius s (k+1)=2*labelRadius s k := by
  simp only [labelRadius, pow_succ]
  ring

theorem radialPotential_range (K r : ℝ) (hK : 0≤K) (hr : 0<r)
    (small : K*r^(-0.01:ℝ)≤1/2) :
    r⁻¹ ^ 2 / 2 ≤ radialPotential K r ∧ radialPotential K r≤r⁻¹ ^ 2 := by
  unfold radialPotential
  have nz := mul_nonneg hK (Real.rpow_nonneg hr.le (-0.01:ℝ))
  constructor
  · rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    linarith
  · exact mul_le_of_le_one_right (sq_nonneg _) (by linarith)

theorem smallAtLabel {s K : ℝ} (hs : 0<s) (hK : 0≤K)
    (small : K*s^(-0.01:ℝ)≤1/2) (j : ℕ) :
    K*(labelRadius s j)^(-0.01:ℝ)≤1/2 := by
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hs (show s≤labelRadius s j from ?_) (by norm_num)) hK).trans small
  simpa [labelRadius] using labelRadius_mono hs.le (Nat.zero_le j)

theorem nonnegLabelValue {s K : ℝ} (hs : 0<s) (hK : 0≤K)
    (small : K*s^(-0.01:ℝ)≤1/2) (l : Option ℕ) : 0≤labelValue s K l := by
  cases l with
  | none => exact le_rfl
  | some j =>
    exact (by positivity : 0≤(labelRadius s j)⁻¹ ^ 2 / 2).trans
      (radialPotential_range K _ hK (labelRadius_pos hs j) (smallAtLabel hs hK small j)).1

/-- The one-step inequality for the corrected potential at a dyadic radius. -/
theorem radialPotential_step (K C r p : ℝ) (hK : 0≤K) (hC : 0≤C) (hr : 0<r)
    (small : K*(r/2)^(-0.01:ℝ)≤1/2) (hp : p≤1/5+C*r^(-0.01:ℝ))
    (credit : (15/4)*C≤K*((4/5)*(2:ℝ)^(0.01:ℝ)+(1/5)*(2:ℝ)^(-0.01:ℝ)-1)) :
    p*radialPotential K (r/2)+(1-p)*radialPotential K (2*r)≤radialPotential K r := by
  have q : (2:ℝ)^(-0.01:ℝ)≤(2:ℝ)^(0.01:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have inner : (r/2)^(-0.01:ℝ)=(2:ℝ)^(0.01:ℝ)*r^(-0.01:ℝ) := by
    rw [Real.div_rpow hr.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
    ring_nf
  have outer : (2*r)^(-0.01:ℝ)=(2:ℝ)^(-0.01:ℝ)*r^(-0.01:ℝ) :=
    Real.mul_rpow (by norm_num) hr.le
  rw [inner, ← mul_assoc] at small
  have h := radialBarrier p (r^(-0.01:ℝ)) C K ((2:ℝ)^(0.01:ℝ)) ((2:ℝ)^(-0.01:ℝ))
    (by positivity) hC hK (by positivity) q small hp credit
  have h' := mul_le_mul_of_nonneg_left h (sq_nonneg r⁻¹)
  unfold radialPotential
  rw [inner,outer, inv_div, mul_inv_rev]
  have eqn : (2/r)^2=4*r⁻¹^2 := by rw [div_eq_mul_inv]; ring
  rw [eqn, show (r⁻¹ * (2:ℝ)⁻¹)^2 = r⁻¹^2/4 by ring]
  convert h' using 1; ring

/-- Histories may encode the proposal stopping time and all observations at that time.
A killed trajectory has label none, and a trajectory at the target stays there. -/
def radialTransition : Option ℕ → Option ℕ → Prop
  | none, j => j=none
  | some 0, j => j=some 0
  | some (k+1), j => j=none ∨ j=some k ∨ j=some (k+2)

/-- The probability mass of a finite event, expressed using sample weights. -/
def radialMass {Ω : Type*} (w : Ω → ℝ) (E : Finset Ω) : ℝ :=
  ∑ ω ∈ E, w ω

set_option maxHeartbeats 800000 in
theorem radialStepOnHistory {Ω : Type*} [DecidableEq Ω] (E : Finset Ω) (w : Ω → ℝ)
    (hw : ∀ ω, 0≤w ω) (next : Ω → Option ℕ) (l : Option ℕ)
    (moves : ∀ ω∈E, radialTransition l (next ω))
    (s K C : ℝ) (hs : 0<s) (hK : 0≤K) (hC : 0≤C)
    (small : K*s^(-0.01:ℝ)≤1/2)
    (credit : (15/4)*C≤K*((4/5)*(2:ℝ)^(0.01:ℝ)+(1/5)*(2:ℝ)^(-0.01:ℝ)-1))
    (inward : ∀ k, l=some (k+1) →
      radialMass w (E.filter (fun ω => next ω=some k)) ≤
        (1/5+C*(labelRadius s (k+1))^(-0.01:ℝ))*radialMass w E) :
    ∑ ω ∈ E, w ω*labelValue s K (next ω) ≤ radialMass w E*labelValue s K l := by
  classical
  cases l with
  | none =>
    simp only [labelValue, mul_zero]
    apply sum_nonpos
    intro ω hω
    have h : next ω=none := moves ω hω
    simp [h,labelValue]
  | some k =>
    cases k with
    | zero =>
      rw [radialMass,sum_mul]
      apply sum_le_sum
      intro ω hω
      have h : next ω=some 0 := moves ω hω
      rw [h]
    | succ k =>
      let r := labelRadius s (k+1)
      let a := radialPotential K (r/2)
      let b := radialPotential K (2*r)
      let p := 1/5+C*r^(-0.01:ℝ)
      have rp : 0<r := labelRadius_pos hs _
      have rlo : r/2=labelRadius s k := by dsimp [r];rw [labelRadius_succ]; ring
      have rhi : 2*r=labelRadius s (k+2) := (labelRadius_succ s (k+1)).symm
      have sa : K*(r/2)^(-0.01:ℝ)≤1/2 := by rw [rlo]; exact smallAtLabel hs hK small _
      have sb : K*(2*r)^(-0.01:ℝ)≤1/2 := by rw [rhi]; exact smallAtLabel hs hK small _
      have ar := radialPotential_range K (r/2) hK (by positivity) sa
      have br := radialPotential_range K (2*r) hK (by positivity) sb
      have bn : 0≤b := (by positivity : 0≤(2*r)⁻¹ ^ 2/2).trans br.1
      have ab : b≤a := by
        apply br.2.trans (le_trans _ ar.1)
        rw [inv_div,mul_inv_rev,show 2/r=2*r⁻¹ by rw [div_eq_mul_inv]]
        norm_num
        nlinarith only [sq_nonneg r⁻¹]
      let sel := fun ω => next ω=some k
      have point : ∀ ω∈E, labelValue s K (next ω)≤b+(if sel ω then a-b else 0) := by
        intro ω hω
        rcases moves ω hω with hh | hh | hh <;> simp only [sel,hh,labelValue]
        · simpa using bn
        · simp [a,rlo]
        · simp [b,rhi]
      have hm : radialMass w E≥0 := sum_nonneg (fun ω _ => hw ω)
      have factor := mul_le_mul_of_nonneg_right (inward k rfl) (sub_nonneg.mpr ab)
      calc
        _ ≤ ∑ ω∈E, w ω*(b+(if sel ω then a-b else 0)) :=
          sum_le_sum (fun ω hω => mul_le_mul_of_nonneg_left (point ω hω) (hw ω))
        _ = radialMass w E*b+radialMass w (E.filter sel)*(a-b) := by
          simp only [radialMass,sum_mul,mul_add, sum_add_distrib,sum_filter,mul_ite,ite_mul,mul_zero,zero_mul]
        _ ≤ radialMass w E*b+(p*radialMass w E)*(a-b) := add_le_add_left factor _
        _ = radialMass w E*(p*a+(1-p)*b) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (radialPotential_step K C r p hK hC rp sa le_rfl credit) hm


set_option maxHeartbeats 1400000 in
/-- Finite optional stopping for the crossing labels. The history may be finer
than the current label. Killing and arrival at the target are absorbing. -/
theorem radialHittingMass {Ω H : Type*} [Fintype Ω] [Fintype H] [DecidableEq H] [DecidableEq Ω]
    (w : Ω → ℝ) (hw : ∀ ω, 0≤w ω) (total : radialMass w univ=1)
    (history : ℕ → Ω → H) (label : ℕ → H → Option ℕ)
    (s K C : ℝ) (hs : 0<s) (hK : 0≤K) (hC : 0≤C)
    (small : K*s^(-0.01:ℝ)≤1/2)
    (credit : (15/4)*C≤K*((4/5)*(2:ℝ)^(0.01:ℝ)+(1/5)*(2:ℝ)^(-0.01:ℝ)-1))
    (k N : ℕ) (initial : ∀ ω, label 0 (history 0 ω)=some k ∨ label 0 (history 0 ω)=none)
    (moves : ∀ j<N, ∀ ω, radialTransition (label j (history j ω)) (label (j+1) (history (j+1) ω)))
    (inward : ∀ j<N, ∀ h k, label j h=some (k+1) →
      radialMass w (univ.filter (fun ω => history j ω=h ∧ label (j+1) (history (j+1) ω)=some k)) ≤
      (1/5+C*(labelRadius s (k+1))^(-0.01:ℝ))*radialMass w (univ.filter (fun ω => history j ω=h))) :
    radialMass w (univ.filter (fun ω => ∃ j≤N, label j (history j ω)=some 0)) ≤
      2*(s/labelRadius s k)^2 := by
  classical
  let L := fun j ω => label j (history j ω)
  let V := fun j => ∑ ω, w ω * labelValue s K (L j ω)
  have dec j (hj : j<N) : V (j+1)≤V j := by
    change (∑ ω, w ω*labelValue s K (L (j+1) ω)) ≤ ∑ ω, w ω*labelValue s K (L j ω)
    rw [← sum_fiberwise univ (history j) (fun ω => w ω*labelValue s K (L (j+1) ω)),
      ← sum_fiberwise univ (history j) (fun ω => w ω*labelValue s K (L j ω))]
    apply sum_le_sum
    intro h _
    let E := univ.filter (fun ω => history j ω=h)
    have M := radialStepOnHistory E w hw (L (j+1)) (label j h)
      (fun ω he => by
        have eq := (mem_filter.mp he).2
        simpa [L,eq] using moves j hj ω) s K C hs hK hC small credit
      (fun l eq => by
        rw [show E.filter (fun ω => L (j+1) ω=some l) =
          univ.filter (fun ω => history j ω=h ∧ label (j+1) (history (j+1) ω)=some l) by
            ext ω
            simp [E,L]]
        exact inward j hj h l eq)
    refine M.trans_eq ?_
    rw [radialMass, sum_mul]
    apply sum_congr rfl
    intro ω he
    have eq : history j ω=h := (mem_filter.mp he).2
    simp [L,eq]
  have init : V 0≤radialPotential K (labelRadius s k) := by
    calc
      _ ≤ ∑ ω, w ω*radialPotential K (labelRadius s k) := by
        apply sum_le_sum
        intro ω _
        apply mul_le_mul_of_nonneg_left _ (hw ω)
        rcases initial ω with live | killed
        · simp [L,live,labelValue]
        · simpa [L,killed,labelValue] using nonnegLabelValue hs hK small (some k)
      _ = _ := by
        rw [← sum_mul]
        change radialMass w univ * _ = _
        rw [total,one_mul]
  have all j (hj : j≤N) : V j≤V 0 := by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact (dec j (by omega)).trans (ih (by omega))
  have absorbed (ω : Ω) (j : ℕ) (hj : j≤N) (hit : L j ω=some 0) : L N ω=some 0 := by
    have preserve : ∀ l, l≤N → L j ω=some 0 → L (j+l) ω=some 0 ∨ N<j+l := by
      intro l hl hit'
      induction l with
      | zero => simpa using (Or.inl hit' : L j ω=some 0 ∨ N<j)
      | succ l ih =>
        by_cases cap : j+(l+1)≤N
        · have prev := (ih (by omega)).resolve_right (by omega)
          have z : radialTransition (some 0) (L ((j+l)+1) ω) := by
            rw [← prev]
            exact moves (j+l) (by omega) ω
          exact Or.inl (by simpa only [Nat.add_assoc] using z)
        · exact Or.inr (by omega)
    have e := (preserve (N-j) (by omega) hit).resolve_right (by omega)
    simpa only [Nat.add_sub_of_le hj] using e
  have eq : univ.filter (fun ω => ∃ j≤N, L j ω=some 0) = univ.filter (fun ω => L N ω=some 0) := by
    ext ω
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun ⟨j,hj,he⟩ => absorbed ω j hj he, fun h => ⟨N,le_rfl,h⟩⟩
  have low := (radialPotential_range K s hK hs small).1
  have high := (radialPotential_range K (labelRadius s k) hK (labelRadius_pos hs k)
    (smallAtLabel hs hK small k)).2
  let A := univ.filter (fun ω => L N ω=some 0)
  have eventBound : radialMass w A*(s⁻¹ ^ 2/2)≤V N := by
    rw [radialMass,sum_mul]
    calc
      _ ≤ ∑ ω∈A, w ω*labelValue s K (L N ω) := by
        apply sum_le_sum
        intro ω hω
        apply mul_le_mul_of_nonneg_left _ (hw ω)
        have hit := (mem_filter.mp hω).2
        simpa [hit,labelValue,labelRadius] using low
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ω _ _ =>
        mul_nonneg (hw ω) (nonnegLabelValue hs hK small (L N ω))
  change radialMass w (univ.filter (fun ω => ∃ j≤N, L j ω=some 0)) ≤ _
  rw [eq]
  have vhigh : V 0≤(labelRadius s k)⁻¹ ^ 2 := init.trans high
  have bound := eventBound.trans ((all N le_rfl).trans vhigh)
  refine ((le_div_iff₀ (show 0<s⁻¹ ^ 2/2 by positivity)).2 bound).trans_eq ?_
  field_simp [hs.ne', (labelRadius_pos hs k).ne']; ring

/-- A step of size at most D overshoots its first crossed annulus boundary
by at most D. The post-crossing radius therefore lies in the start band
for the next label whenever its relative start band is at least D. -/
theorem radialBoundaryOvershoot (r x y D : ℝ) (lo : r/2<x) (hi : x<2*r)
    (jump : |y-x|≤D) :
    (y≤r/2 → |y-r/2|≤D) ∧ (2*r≤y → |y-2*r|≤D) := by
  rw [abs_le] at jump
  constructor <;> intro h <;> rw [abs_le] <;> constructor <;> linarith only [jump.1,jump.2,h,lo,hi]

theorem radialStartBand (r y D : ℝ) (hr : 0<r) (overshoot : |y-r|≤D)
    (small : D≤r*r^(-0.01:ℝ)) :
    1-r^(-0.01:ℝ)≤y/r ∧ y/r≤1+r^(-0.01:ℝ) := by
  rw [abs_le] at overshoot
  constructor
  · apply (le_div_iff₀ hr).2
    nlinarith only [overshoot.1, small]
  · apply (div_le_iff₀ hr).2
    nlinarith only [overshoot.2, small]

/-- The actual hit cannot occur strictly before the first crossing at a
label above the target. If that label is adjacent to the target, the
crossing tick itself carries the target label. -/
theorem radialTargetNeedsCrossing (s : ℝ) (hs : 0<s) (k : ℕ) (y : ℝ)
    (inside : labelRadius s k<y) : s<y := by
  exact (show s≤labelRadius s k by
    simpa [labelRadius] using labelRadius_mono hs.le (Nat.zero_le k)).trans_lt inside

#print axioms radialHittingMass
#print axioms radialBoundaryOvershoot


open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- Convert a bound on an event under the law conditioned on a history
into the unnormalized mass inequality used in finite optional stopping. -/
theorem radialConditionalMass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (E A : Set Ω) (mE : MeasurableSet E) (p : ℝ) (hp : 0≤p)
    (h : (ProbabilityTheory.cond μ E) A ≤ ENNReal.ofReal p) :
    μ.real (E ∩ A) ≤ p*μ.real E := by
  by_cases z : μ E=0
  · have z' : μ (E∩A)=0 := le_antisymm ((measure_mono inter_subset_left).trans_eq z) bot_le
    simp [Measure.real,z,z']
  · have ep : 0<μ.real E := ENNReal.toReal_pos z (measure_ne_top _ _)
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ProbabilityTheory.cond_apply mE,ENNReal.toReal_mul,ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hp] at h'
    exact (div_le_iff₀ ep).1 (by simpa only [div_eq_mul_inv,mul_comm,Measure.real] using h')

set_option maxHeartbeats 1000000 in
/-- The stopped hitting estimate under an actual finite probability law.
A history can in particular be the time and proposal prefix from Lemma 3.2.
A conditional annulus bound for an event containing the inward transition
suffices; the transition need not be the entire annulus event. -/
theorem radialHittingProbability {Ω H : Type*} [Fintype Ω] [Fintype H] [DecidableEq Ω]
    [DecidableEq H] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (history : ℕ → Ω → H)
    (label : ℕ → H → Option ℕ) (s K C : ℝ) (hs : 0<s) (hK : 0≤K) (hC : 0≤C)
    (small : K*s^(-0.01:ℝ)≤1/2)
    (credit : (15/4)*C≤K*((4/5)*(2:ℝ)^(0.01:ℝ)+(1/5)*(2:ℝ)^(-0.01:ℝ)-1))
    (k N : ℕ) (initial : ∀ ω, label 0 (history 0 ω)=some k ∨ label 0 (history 0 ω)=none)
    (moves : ∀ j<N, ∀ ω, radialTransition (label j (history j ω)) (label (j+1) (history (j+1) ω)))
    (annulus : ∀ j<N, ∀ h l, label j h=some (l+1) →
      let E := {ω | history j ω=h}
      let A := {ω | label (j+1) (history (j+1) ω)=some l}
      μ E ≠ 0 →
      ∃ B : Set Ω, E∩A ⊆ B ∧
        (ProbabilityTheory.cond μ E) B ≤
          ENNReal.ofReal (1/5+C*(labelRadius s (l+1))^(-0.01:ℝ))) :
    μ.real {ω | ∃ j≤N, label j (history j ω)=some 0} ≤ 2*(s/labelRadius s k)^2 := by
  classical
  let w := fun ω : Ω => μ.real {ω}
  have mw (F : Finset Ω) : radialMass w F=μ.real (F : Set Ω) :=
    sum_measureReal_singleton F
  have total : radialMass w univ=1 := by rw [mw,coe_univ,measureReal_univ_eq_one]
  have result := radialHittingMass w (fun _ => ENNReal.toReal_nonneg) total history label s K C
    hs hK hC small credit k N initial moves
  have ev : ((univ.filter (fun ω => ∃ j≤N, label j (history j ω)=some 0) : Finset Ω) : Set Ω) =
      {ω | ∃ j≤N, label j (history j ω)=some 0} := by ext ω; simp
  rw [← ev, ← mw]
  apply result
  intro j hj h l eq
  rw [mw,mw]
  simp only [coe_filter, Finset.mem_univ, true_and]
  let E := {ω | history j ω=h}
  let A := {ω | label (j+1) (history (j+1) ω)=some l}
  let p := 1/5+C*(labelRadius s (l+1))^(-0.01:ℝ)
  have inter : {ω | history j ω=h ∧ label (j+1) (history (j+1) ω)=some l} = E∩A := rfl
  rw [inter]
  have mE : MeasurableSet E := (Set.to_countable E).measurableSet
  have hp : 0≤p := by
    dsimp [p]
    exact add_nonneg (by norm_num) (mul_nonneg hC (Real.rpow_nonneg (labelRadius_pos hs _).le _))
  apply radialConditionalMass μ E A mE p hp
  by_cases pos : μ E=0
  · have z : μ (E∩A)=0 := le_antisymm ((measure_mono inter_subset_left).trans_eq pos) bot_le
    rw [ProbabilityTheory.cond_apply mE,z,mul_zero]
    exact bot_le
  · obtain ⟨B,sub,hB⟩ := annulus j hj h l eq pos
    rw [ProbabilityTheory.cond_apply mE] at hB ⊢
    have sub' : E∩A ⊆ E∩B := fun ω hω => ⟨hω.1,sub hω⟩
    exact (mul_le_mul_left' (measure_mono sub') _).trans hB

/-- Any first inward boundary crossing strictly before killing is an event
of the exact form used by the stopped annulus comparison. -/
theorem firstInwardBoundaryEvent (X : ℕ → ℝ) (r T : ℝ) (hr : 0<r) (t kill : ℕ)
    (hT : (t:ℝ)≤T) (hk : t<kill) (hit : X t≤r/2)
    (interior : ∀ j<t, X j<2*r) :
    inwardAtTicks (fun u => X ⌊u⌋₊ / r) kill T (1/2) 2 := by
  refine ⟨t,hT,hk,?_,?_⟩
  · simpa only [Nat.floor_natCast] using (div_le_iff₀ hr).2 (by linarith only [hit])
  · intro j hj
    simp only [Nat.floor_natCast]
    apply (div_lt_iff₀ hr).2
    rcases lt_or_eq_of_le hj with h | h
    · exact interior j h
    · rw [h]
      linarith only [hr,hit]

open PathMaximum ProposalArrays

/-- An inward crossing cannot skip the target: at radius at least 2s, an
overshoot strictly smaller than s still leaves the walk outside radius s. -/
theorem noSkipRadialTarget {s D y : ℝ} (hs : 0<s) (hD : D<s) (j : ℕ)
    (overshoot : |y-labelRadius s (j+1)|≤D) : s<y := by
  have h := labelRadius_mono hs.le (show 1≤j+1 by omega)
  simp only [labelRadius_succ,labelRadius,pow_one] at h
  have l := (abs_le.mp overshoot).1
  unfold labelRadius at l
  linarith only [h,l,hD]

theorem radialNormStep {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (x u v : Cell d) (J : ℝ) (bound : ∀ w : Cell d, ‖Matrix.toEuclideanLin W w‖≤2*‖w‖)
    (step : ‖v-u‖≤J) :
    |‖Matrix.toEuclideanLin W (v-x)‖-‖Matrix.toEuclideanLin W (u-x)‖|≤2*J := by
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← map_sub,sub_sub_sub_cancel_right]
  exact (bound _).trans (mul_le_mul_of_nonneg_left step (by norm_num))

#print axioms radialHittingProbability
#print axioms firstInwardBoundaryEvent
#print axioms noSkipRadialTarget
#print axioms radialNormStep


/-- At a proposal tick, the normalized annulus radius is exactly the
whitened distance from the target, even when the walk retains old marks. -/
theorem stoppedRadius_atTick {d : ℕ} {I L : Type*} (T : Table (Cell d) I L) (i : I)
    (W : Matrix (Fin d) (Fin d) ℝ) (x : Cell d) (r : ℝ) {M : ℕ}
    (w : Fin M → Rows I L) (k j : ℕ) :
    stoppedRadius T i W x r k w j =
      ‖Matrix.toEuclideanLin W (pos T i (List.ofFn w) (k+j)-x)‖/r := by
  simp only [stoppedRadius,annulusRadius,← Nat.cast_add,proposalPath_atTick]

/-- The inward transition of a proposal crossing is contained in the event
bounded by stoppedAnnulusCrossing, with the same matrix on both sides. -/
theorem proposalInwardCrossing {d : ℕ} {I L : Type*} (T : Table (Cell d) I L) (i : I)
    (W : Matrix (Fin d) (Fin d) ℝ) (x : Cell d) (r : ℝ) (hr : 0<r) {M : ℕ}
    (w : Fin M → Rows I L) (k t kill : ℕ) (elapsed : ℝ)
    (hT : (t:ℝ)≤elapsed) (hk : t<kill)
    (hit : ‖Matrix.toEuclideanLin W (pos T i (List.ofFn w) (k+t)-x)‖≤r/2)
    (before : ∀ j<t, ‖Matrix.toEuclideanLin W (pos T i (List.ofFn w) (k+j)-x)‖<2*r) :
    inwardAtTicks (stoppedRadius T i W x r k w) kill elapsed (1/2) 2 := by
  refine ⟨t,hT,hk,?_,?_⟩
  · rw [stoppedRadius_atTick,div_le_iff₀ hr]
    linarith only [hit]
  · intro j hj
    rw [stoppedRadius_atTick,div_lt_iff₀ hr]
    rcases lt_or_eq_of_le hj with lt | eq
    · exact before j lt
    · rw [eq]
      linarith only [hit,hr]

theorem radialCredit (C : ℝ) (hC : 0≤C) :
    ∃ K : ℝ, 0≤K ∧ (15/4)*C≤K*((4/5)*(2:ℝ)^(0.01:ℝ)+(1/5)*(2:ℝ)^(-0.01:ℝ)-1) := by
  let q := (2:ℝ)^(0.01:ℝ)
  have qgt : 1<q := Real.one_lt_rpow (by norm_num) (by norm_num)
  have qp : 0<q := zero_lt_one.trans qgt
  have qi : q⁻¹<1 := inv_lt_one_of_one_lt₀ qgt
  have negpow : (2:ℝ)^(-0.01:ℝ)=q⁻¹ := Real.rpow_neg (by norm_num) _
  rw [negpow]
  let m := (4/5)*q+(1/5)*q⁻¹-1
  have e : m=(q-1)*(4-q⁻¹)/5 := by
    dsimp [m]
    field_simp [qp.ne']; ring
  have mp : 0<m := by rw [e]; exact div_pos (mul_pos (sub_pos.mpr qgt) (by linarith)) (by norm_num)
  exact ⟨((15/4)*C)/m,by positivity,(div_mul_cancel₀ _ mp.ne').ge⟩

#print axioms proposalInwardCrossing
#print axioms radialCredit


private theorem radialInterval (τ : ℕ → ℕ) (t N : ℕ) (lo : τ 0≤t) (hi : t<τ (N+1)) :
    ∃ j≤N, τ j≤t ∧ t<τ (j+1) := by
  induction N with
  | zero => exact ⟨0,le_rfl,lo,hi⟩
  | succ j ih =>
    by_cases prev : t<τ (j+1)
    · obtain ⟨l,hl,ha,hb⟩ := ih prev
      exact ⟨l,hl.trans (Nat.le_succ _),ha,hb⟩
    · exact ⟨j+1,le_rfl,le_of_not_gt prev,hi⟩

/-- A finite crossing record covers the actual visits up to killing. At a
recorded crossing time use its overshoot bound; between records use the
strict lower annulus boundary from the last live label. -/
theorem physicalRadialHit (X : ℕ → ℝ) (label : ℕ → Option ℕ) (τ : ℕ → ℕ)
    (N kill t : ℕ) (s D : ℝ) (hs : 0<s) (hD : D<s)
    (included : τ 0≤t) (finish : t<τ (N+1)) (alive : t<kill) (hit : X t≤s)
    (dead : ∀ j≤N, label j=none → kill≤τ j)
    (start : ∀ j≤N, ∀ k, label j=some (k+1) →
      |X (τ j)-labelRadius s (k+1)|≤D)
    (interior : ∀ j≤N, ∀ k, label j=some (k+1) →
      ∀ u, τ j<u → u<τ (j+1) → u<kill → labelRadius s k<X u) :
    ∃ j≤N, label j=some 0 := by
  obtain ⟨j,hj,lo,hi⟩ := radialInterval τ t N included finish
  cases e : label j with
  | none => exact (not_lt_of_ge ((dead j hj e).trans lo) alive).elim
  | some k =>
    cases k with
    | zero => exact ⟨j,hj,e⟩
    | succ k =>
      have above : s<X t := by
        rcases lt_or_eq_of_le lo with lt | eq
        · exact radialTargetNeedsCrossing s hs k _ (interior j hj k e t lt hi alive)
        · rw [← eq]
          exact noSkipRadialTarget hs hD k (start j hj k e)
      exact (not_le_of_gt above hit).elim

#print axioms physicalRadialHit


/-- Lift a bound for the dyadic labels to the actual physical radius, using
the record's pre-killing coverage. The initial physical radius may be up
to twice the starting label, as in the choice of initial dyadic scale. -/
theorem physicalRadialHittingProbability {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℕ → ℝ) (label : Ω → ℕ → Option ℕ)
    (τ : Ω → ℕ → ℕ) (kill : Ω → ℕ) (N : ℕ) (s D r R : ℝ)
    (hs : 0<s) (hD : D<s) (hr : 0<r) (hR : 0<R) (rel : R≤2*r)
    (approach : ∀ ω t, t<τ ω 0 → s<X ω t)
    (finish : ∀ ω, kill ω≤τ ω (N+1))
    (dead : ∀ ω j, j≤N → label ω j=none → kill ω≤τ ω j)
    (start : ∀ ω j, j≤N → ∀ k, label ω j=some (k+1) →
      |X ω (τ ω j)-labelRadius s (k+1)|≤D)
    (interior : ∀ ω j, j≤N → ∀ k, label ω j=some (k+1) →
      ∀ u, τ ω j<u → u<τ ω (j+1) → u<kill ω → labelRadius s k<X ω u)
    (dyadic : μ.real {ω | ∃ j≤N, label ω j=some 0} ≤ 2*(s/r)^2) :
    μ.real {ω | ∃ t, t<kill ω ∧ X ω t≤s}≤8*(s/R)^2 := by
  refine ((measureReal_mono ?_).trans dyadic).trans ?_
  · intro ω h
    obtain ⟨t,alive,hit⟩ := h
    have ht : τ ω 0≤t := le_of_not_gt (fun early => not_le_of_gt (approach ω t early) hit)
    exact physicalRadialHit (X ω) (label ω) (τ ω) N (kill ω) t s D hs hD ht
      (alive.trans_le (finish ω)) alive hit (dead ω) (start ω) (interior ω)
  · have ratios : s/r≤2*(s/R) := by
      calc
        s/r ≤ s/(R/2) := div_le_div_of_nonneg_left hs.le (by positivity) (by linarith only [rel])
        _ = 2*(s/R) := by field_simp; ring
    have squared := pow_le_pow_left₀ (div_nonneg hs.le hr.le) ratios 2
    nlinarith only [squared]

#print axioms physicalRadialHittingProbability


/-- First boundary tick after the current crossing, defaulting to the
killing tick. Equality with the killing tick counts as killing. -/
noncomputable def radialNextTick (X : ℕ → ℝ) (r : ℝ) (j kill : ℕ) : ℕ := by
  classical
  exact if h : ∃ t, j<t ∧ t<kill ∧ (X t≤r/2 ∨ 2*r≤X t) then Nat.find h else kill

theorem radialNextTick_spec (X : ℕ → ℝ) (r : ℝ) (j kill : ℕ) (alive : j<kill) :
    let τ := radialNextTick X r j kill
    j<τ ∧ τ≤kill ∧
    (∀ t, j<t → t<τ → r/2<X t ∧ X t<2*r) ∧
    (τ<kill → X τ≤r/2 ∨ 2*r≤X τ) := by
  classical
  unfold radialNextTick
  by_cases h : ∃ t, j<t ∧ t<kill ∧ (X t≤r/2 ∨ 2*r≤X t)
  · rw [dif_pos h]
    have spec := Nat.find_spec h
    refine ⟨spec.1,spec.2.1.le,?_,fun _ => spec.2.2⟩
    intro t lo hi
    refine ⟨?_,?_⟩ <;> by_contra! hit
    · exact (Nat.find_min h hi) ⟨lo,hi.trans spec.2.1,Or.inl hit⟩
    · exact (Nat.find_min h hi) ⟨lo,hi.trans spec.2.1,Or.inr hit⟩
  · rw [dif_neg h]
    refine ⟨alive,le_rfl,?_,fun impossible => (lt_irrefl _ impossible).elim⟩
    intro t lo hi
    refine ⟨?_,?_⟩ <;> by_contra! hit
    · exact h ⟨t,lo,hi,Or.inl hit⟩
    · exact h ⟨t,lo,hi,Or.inr hit⟩

/-- Observing the radius through the next crossing tick determines that
tick. A killing clock whose output is determined by this prefix can be
substituted without changing this argument. -/
theorem radialNextTick_prefix (X Y : ℕ → ℝ) (r : ℝ) (j a b : ℕ)
    (ha : j<a) (hb : j<b)
    (paths : ∀ t≤radialNextTick X r j a, X t=Y t)
    (kill : (a≤radialNextTick X r j a ∨ b≤radialNextTick X r j a) → a=b) :
    radialNextTick Y r j b=radialNextTick X r j a := by
  let x := radialNextTick X r j a
  let y := radialNextTick Y r j b
  obtain ⟨jx,xa,innerX,atX⟩ := radialNextTick_spec X r j a ha
  obtain ⟨jy,yb,innerY,atY⟩ := radialNextTick_spec Y r j b hb
  change x≤a at xa
  change y≤b at yb
  change y=x
  have noEarly : ¬y<x := by
    intro early
    have earlyB : y<b := by
      by_contra! killed
      have ekill := kill (Or.inr (killed.trans early.le))
      omega
    have p := innerX y jy early
    rw [paths y early.le] at p
    rcases atY earlyB with inward | outward
    · exact not_le_of_gt p.1 inward
    · exact not_le_of_gt p.2 outward
  apply le_antisymm _ (le_of_not_gt noEarly)
  by_contra! late
  have xbefore : x<a := by
    by_contra! after
    have ekill := kill (Or.inl after)
    omega
  have p := innerY x jx late
  rw [← paths x le_rfl] at p
  rcases atX xbefore with inward | outward
  · exact not_le_of_gt p.1 inward
  · exact not_le_of_gt p.2 outward

#print axioms radialNextTick_prefix


/-- Composing a live proposal stopping rule with the next annulus exit
again gives a proposal stopping rule. The start, radius observable, and
killing time may depend on the rows already read. -/
theorem proposalRadialNextTick {A : Type*} {M : ℕ}
    (X : (Fin M → A) → ℕ → ℝ) (start kill : (Fin M → A) → ℕ)
    (r : (Fin M → A) → ℝ)
    (observed : ∀ t w v, (∀ j : Fin M, j.val<t → w j=v j) → X w t=X v t)
    (startStop : ProposalStoppingRule start) (killStop : ProposalStoppingRule kill)
    (knownRadius : ∀ w v, (∀ j : Fin M, j.val<start w → w j=v j) → r w=r v)
    (alive : ∀ w, start w<kill w) :
    ProposalStoppingRule (fun w => radialNextTick (X w) (r w) (start w) (kill w)) := by
  intro w v same
  let t := radialNextTick (X w) (r w) (start w) (kill w)
  have time : start w<t := (radialNextTick_spec (X w) (r w) (start w) (kill w) (alive w)).1
  have agree : ∀ j : Fin M, j.val<start w → w j=v j :=
    fun j hj => same j (hj.trans time)
  have starts : start v=start w := startStop w v agree
  have live : start w<kill v := starts ▸ alive v
  change radialNextTick (X v) (r v) (start v) (kill v)=t
  rw [← knownRadius w v agree,starts]
  apply radialNextTick_prefix (X w) (X v) (r w) (start w) (kill w) (kill v) (alive w) live
  · intro k hk
    exact observed k w v (fun j hj => same j (hj.trans_le hk))
  · intro h
    rcases h with a | b
    · exact (killStop w v (fun j hj => same j (hj.trans_le a))).symm
    · exact killStop v w (fun j hj => (same j (hj.trans_le b)).symm)

#print axioms proposalRadialNextTick


/-- Whitened ORRW radii at proposal ticks are determined by the rows
strictly preceding those ticks. -/
theorem proposalRadiusObserved {d : ℕ} {I L : Type*} (T : Table (Cell d) I L) (i : I)
    (W : Matrix (Fin d) (Fin d) ℝ) (x : Cell d) {M : ℕ}
    (t : ℕ) (w v : Fin M → Rows I L)
    (past : ∀ j : Fin M, j.val<t → w j=v j) :
    ‖Matrix.toEuclideanLin W (pos T i (List.ofFn w) t-x)‖ =
    ‖Matrix.toEuclideanLin W (pos T i (List.ofFn v) t-x)‖ := by
  by_cases ht : t≤M
  · have prefixEq : proposalPrefix t ht w=proposalPrefix t ht v := by
      funext j
      exact past (Fin.castLE ht j) j.isLt
    have take : (List.ofFn w).take t=(List.ofFn v).take t := by
      rw [← prefixList ht w,← prefixList ht v,prefixEq]
    simp only [pos,take]
  · have all : w=v := funext (fun j => past j (j.isLt.trans_le (Nat.le_of_not_ge ht)))
    rw [all]

#print axioms proposalRadiusObserved

end ORRW.Theorem11.Coupling
