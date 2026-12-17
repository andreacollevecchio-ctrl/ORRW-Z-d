import ProposalBlocks

/-! # Oscillations on complete groups and the final incomplete interval -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal BigOperators InnerProductSpace

namespace ORRW.Theorem11.Coupling
open PathMaximum

/-- A continuous process with centred Gaussian coordinate increments of
variance at most A|t-s| has a uniform closed-interval oscillation bound.
The law may already be on a coupling space. -/
theorem gaussianInterval {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ → Ω → Cell d)
    (paths : ∀ w, Continuous (fun t => B t w)) (obs : ∀ t, Measurable (B t))
    (A : ℝ) (ap : 0 ≤ A) (b : OrthonormalBasis (Fin d) ℝ (Cell d))
    (law : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ i : Fin d, ∃ v : ℝ≥0, (v:ℝ) ≤ A*|t-s| ∧
      P.map (fun w => ⟪b i,B t w-B s w⟫_ℝ)=gaussianReal 0 v)
    (s h u : ℝ) (sp : 0 ≤ s) (hp : 0 ≤ h) (up : 0 < u) :
    P.real {w | ∃ t ∈ Icc (0:ℝ) 1, u < dist (B (s+h*t) w) (B s w)} ≤
      ((2*16*2^300)*vectorNormalMoment d 300*A^150)*h^150/u^300 := by
  let X := fun (t : ℝ) w => B (s+h*t) w
  let H := vectorNormalMoment d 300*A^150*h^150
  have mp : 0 ≤ normalMoment 300 := integral_nonneg (fun _ => pow_nonneg (abs_nonneg _) _)
  have hp' : 0 ≤ H := by dsimp [H,vectorNormalMoment];positivity
  have inc (r t v : ℝ) (rp : 0 ≤ r) (tp : 0 ≤ t) (vp : 0 < v) :
      P.real {w | v < dist (X t w) (X r w)} ≤ H*|t-r|^150/v^300 := by
    let Z := fun w => X t w-X r w
    have mz : Measurable Z := (obs _).sub (obs _)
    choose var cap marg using law (s+h*r) (s+h*t) (by positivity) (by positivity)
    have dis : |(s+h*t)-(s+h*r)|=h*|t-r| := by rw [show (s+h*t)-(s+h*r)=h*(t-r) by ring,abs_mul,abs_of_nonneg hp]
    rw [dis] at cap
    have ⟨ig,mg⟩ := gaussianVectorMoment P Z mz b 300 (by decide) var _ marg cap
    have mk := mul_meas_ge_le_integral_of_nonneg (ae_of_all P (fun w => pow_nonneg (norm_nonneg (Z w)) 300)) ig (v^300)
    have sub : {w | v < dist (X t w) (X r w)} ⊆ {w | v^300 ≤ ‖Z w‖^300} := by
      intro w hw;exact pow_le_pow_left₀ vp.le ((show v < ‖Z w‖ from hw).le) 300
    apply (le_div_iff₀ (pow_pos vp _)).mpr
    refine (mul_le_mul_of_nonneg_right (measureReal_mono sub) (pow_nonneg vp.le _)).trans ?_
    rw [mul_comm];refine mk.trans (mg.trans ?_)
    rw [Fintype.card_fin,show (300:ℕ)=2*150 by decide,pow_mul,Real.sq_sqrt (by positivity),mul_pow,mul_pow]
    apply le_of_eq;dsimp [H];ring
  have c := continuousOscillation P X (fun w => (paths w).comp (continuous_const.add
    (continuous_const.mul continuous_id))) H u hp' up inc
  simpa only [X,mul_zero,add_zero,H,mul_assoc] using c

/-- Explicitly includes a last interval of m mod k² ticks after the k
complete groups of k pieces of length floor(m/k²). -/
theorem brownianGridAndRemainder {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ → Ω → Cell d)
    (paths : ∀ w, Continuous (fun t => B t w)) (obs : ∀ t, Measurable (B t))
    (A : ℝ) (ap : 0 ≤ A)
    (law : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ i : Fin d, ∃ v : ℝ≥0, (v:ℝ) ≤ A*|t-s| ∧
      P.map (fun w => ⟪EuclideanSpace.basisFun (Fin d) ℝ i,B t w-B s w⟫_ℝ)=gaussianReal 0 v)
    (m : ℕ) (hm : 1 ≤ m) :
    let k := ⌊(m:ℝ)^(0.20:ℝ)⌋₊
    let l := m/k^2
    let start := fun j : Fin (k+1) => ((j:ℕ)*k*l:ℕ)
    let len := fun j : Fin (k+1) => if j.val=k then m%k^2 else k*l
    P.real (⋃ j, {w | ∃ t ∈ Icc (0:ℝ) 1,
      (m:ℝ)^(0.47:ℝ) < dist (B ((start j:ℝ)+(len j:ℝ)*t) w) (B (start j) w)}) ≤
      (2*((2*16*2^300)*vectorNormalMoment d 300*A^150)*4^150)*(m:ℝ)^(-20.8:ℝ) := by
  intro k l start len
  obtain ⟨kp,kcap,lcap⟩ := pieceDimensions m hm
  change ((k^2:ℕ):ℝ) ≤ (m:ℝ)^(0.40:ℝ) at kcap
  let C := (2*16*2^300)*vectorNormalMoment d 300*A^150
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have mo : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have kc : (k:ℝ) ≤ (m:ℝ)^(0.20:ℝ) := Nat.floor_le (Real.rpow_nonneg mp.le _)
  have cp : 0 ≤ C := by
    have h : 0 ≤ normalMoment 300 := integral_nonneg (fun _ => pow_nonneg (abs_nonneg _) _)
    dsimp [C,vectorNormalMoment];positivity
  have lg (j : Fin (k+1)) : (len j:ℝ) ≤ 4*(m:ℝ)^(0.80:ℝ) := by
    dsimp only [len]
    split
    · have h : (m%k^2:ℕ) ≤ k^2 := (Nat.mod_lt _ (pow_pos kp 2)).le
      have g : (m:ℝ)^(0.40:ℝ) ≤ (m:ℝ)^(0.80:ℝ) := Real.rpow_le_rpow_of_exponent_le mo (by norm_num)
      linarith only [show ((m%k^2:ℕ):ℝ) ≤ ((k^2:ℕ):ℝ) by exact_mod_cast h,kcap,g,Real.rpow_nonneg mp.le (0.80:ℝ)]
    · push_cast
      calc
        _ ≤ (m:ℝ)^(0.20:ℝ)*(4*(m:ℝ)^(0.60:ℝ)) := mul_le_mul kc lcap (Nat.cast_nonneg _) (Real.rpow_nonneg mp.le _)
        _ = _ := by rw [mul_left_comm,← Real.rpow_add mp];norm_num
  have num : ((k+1:ℕ):ℝ) ≤ 2*(m:ℝ)^(0.20:ℝ) := by
    push_cast;linarith only [kc,Real.one_le_rpow mo (by norm_num : (0:ℝ) ≤ 0.20)]
  let u := (m:ℝ)^(0.47:ℝ)
  have up : 0 < u := Real.rpow_pos_of_pos mp _
  refine (measureReal_iUnion_fintype_le _).trans ?_
  have each (j : Fin (k+1)) := gaussianInterval P B paths obs A ap (EuclideanSpace.basisFun (Fin d) ℝ) law
    (start j) (len j) u (Nat.cast_nonneg _) (Nat.cast_nonneg _) up
  have bd (j : Fin (k+1)) : C*(len j:ℝ)^150/u^300 ≤ C*(4*(m:ℝ)^(0.80:ℝ))^150/u^300 := by
    gcongr;exact lg j
  refine (Finset.sum_le_sum (fun j _ => (each j).trans (bd j))).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right num (by positivity)).trans ?_
  have id (e : ℝ) (n : ℕ) : ((m:ℝ)^e)^n=(m:ℝ)^(e*n) := by rw [Real.rpow_mul mp.le,Real.rpow_natCast]
  dsimp only [u]
  rw [mul_pow,id,id]
  apply le_of_eq
  calc
    _ = (2*C*4^150)*(((m:ℝ)^(0.20:ℝ)*(m:ℝ)^(0.80*(150:ℝ)))/(m:ℝ)^(0.47*(300:ℝ))) := by ring
    _ = _ := by rw [← Real.rpow_add mp,← Real.rpow_sub mp];norm_num [C]

end ORRW.Theorem11.Coupling

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal NNReal BigOperators InnerProductSpace
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization GridCoupling

/-- Distribution of a deterministic window of the original iid row word.
The event may depend on every tick in the window. -/
theorem windowProbability {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (ν : Measure A) [IsProbabilityMeasure ν] (m c h : ℕ) (fit : c+h ≤ m) (U : List A → Prop) :
    (iid ν m).real {w | U (((List.ofFn w).drop c).take h)}=(iid ν h).real {w | U (List.ofFn w)} := by
  let s := m-(c+h)
  have eqn : m=c+(h+s) := by dsimp [s];omega
  rw [eqn]
  rw [eventAppend ν c (h+s) (fun l => U ((l.drop c).take h))]
  have drop (x : Fin c → A) (y : Fin (h+s) → A) : (List.ofFn x++List.ofFn y).drop c=List.ofFn y := by
    simpa only [List.length_ofFn] using List.drop_left (l₁:=List.ofFn x) (l₂:=List.ofFn y)
  have a : {z : (Fin c → A) × (Fin (h+s) → A) | U (((List.ofFn z.1++List.ofFn z.2).drop c).take h)}=
      Set.univ ×ˢ {y | U ((List.ofFn y).take h)} := by ext z;simp [drop]
  rw [a,measureReal_def,Measure.prod_prod,measure_univ,one_mul,← measureReal_def,eventAppend ν h s (fun l => U (l.take h))]
  have take (x : Fin h → A) (y : Fin s → A) : (List.ofFn x++List.ofFn y).take h=List.ofFn x := by
    simpa only [List.length_ofFn] using List.take_left (l₁:=List.ofFn x) (l₂:=List.ofFn y)
  have b : {z : (Fin h → A) × (Fin s → A) | U ((List.ofFn z.1++List.ofFn z.2).take h)}=
      {x | U (List.ofFn x)} ×ˢ Set.univ := by ext z;simp [take]
  rw [b,measureReal_def,Measure.prod_prod,measure_univ,mul_one];rfl

/-- Interpolation also covers an interval of zero length. At the last
integer tick the right interpolation endpoint is clipped to that tick. -/
noncomputable def walkWindow {d : ℕ} {I L : Type*} (T : Table (Cell d) I L) (s : I)
    (w : List (Rows I L)) (c h j : ℕ) (θ : ℝ) :=
  (1-θ) • (pos T s w (c+j)-pos T s w c)+θ • (pos T s w (c+min (j+1) h)-pos T s w c)

private theorem convexRadius {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) (t R : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) (bx : ‖x‖ ≤ R) (by' : ‖y‖ ≤ R) :
    ‖(1-t) • x+t • y‖ ≤ R := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hi),abs_of_nonneg lo]
  nlinarith only [mul_le_mul_of_nonneg_left bx (sub_nonneg.mpr hi),mul_le_mul_of_nonneg_left by' lo]

theorem walkWindowBound {d : ℕ} {I L : Type*} (T : Table (Cell d) I L) (i : I)
    (w : List (Rows I L)) (c h : ℕ) (fit : c+h ≤ w.length) (δ u : ℝ)
    (good : SpliceOK T i (w.take c) (w.drop c) δ)
    (fresh : ∀ s, peak T s ((w.drop c).take h) ≤ u) :
    ∀ j ≤ h, ∀ θ ∈ Icc (0:ℝ) 1, ‖walkWindow T i w c h j θ‖ ≤ δ+u := by
  let st := run T (0,i,∅) (w.take c)
  have tick (j : ℕ) (hj : j ≤ h) : ‖pos T i w (c+j)-pos T i w c‖ ≤ δ+u := by
    have eqn : w.take (c+j)=(w.take c)++(w.drop c).take j := by
      calc
        _ = (w.take c++w.drop c).take (c+j) := by rw [List.take_append_drop]
        _ = _ := by
          have len : (w.take c).length=c := by simp;omega
          rw [List.take_append_eq_append_take,List.take_of_length_le (show (w.take c).length ≤ c+j by omega),len,Nat.add_sub_cancel_left]
    have state : (run T st ((w.drop c).take j)).1=pos T i w (c+j) := by
      simp only [pos,eqn,run,List.foldl_append,st]
    have g := good j (by rw [List.length_drop];omega)
    change ‖(run T st ((w.drop c).take j)).1-st.1-pos T st.2.1 (w.drop c) j‖ ≤ δ at g
    rw [state] at g
    have peak := at_le_peak T st.2.1 ((w.drop c).take h) j (by simp;omega)
    have peq : pos T st.2.1 ((w.drop c).take h) j=pos T st.2.1 (w.drop c) j := by simp [pos,List.take_take,min_eq_left hj]
    rw [peq] at peak
    have bd := (norm_sub_le (pos T i w (c+j)-st.1-pos T st.2.1 (w.drop c) j) (-pos T st.2.1 (w.drop c) j))
    simp only [sub_neg_eq_add,sub_add_cancel,norm_neg] at bd
    exact bd.trans (add_le_add g (peak.trans (fresh _)))
  intro j hj θ hθ
  exact convexRadius _ _ θ _ hθ.1 hθ.2 (tick j hj) (tick _ (min_le_right ..))

/-- Oscillation on an interval of the original reinforced path with all
marks carried in. No independence from the type at the cut is needed. -/
theorem originalWindowTail {d : ℕ} {I L : Type*} [Fintype I] [Fintype L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (T : Table (Cell d) I L) (ν : Measure (Rows I L)) [IsProbabilityMeasure ν]
    (i : I) (m c h : ℕ) (fit : c+h ≤ m) (u H : ℝ) (up : 0<u)
    (splice : (words ν m).real (FullBad T i c m) ≤ 1/(m:ℝ)^200)
    (high : ∀ s, peakMoment T ν s h ≤ H*(h:ℝ)^150) :
    (words ν m).real {w | ∃ j ≤ h, ∃ θ ∈ Icc (0:ℝ) 1,
      (m:ℝ)^(0.06:ℝ)+u < ‖walkWindow T i (List.ofFn w) c h j θ‖} ≤
      1/(m:ℝ)^200+(Fintype.card I:ℝ)*(H*(h:ℝ)^150/u^300) := by
  let E := fun s : I => {w : Fin m → Rows I L | u < peak T s (((List.ofFn w).drop c).take h)}
  have each (s : I) : (words ν m).real (E s) ≤ H*(h:ℝ)^150/u^300 := by
    rw [show (words ν m).real (E s)=(words ν h).real {w | u < peak T s (List.ofFn w)} from windowProbability ν m c h fit (fun v => u < peak T s v)]
    let F := fun w : Fin h → Rows I L => peak T s (List.ofFn w)
    have non (w) : 0 ≤ F w := peak_nonneg ..
    have mk := mul_meas_ge_le_integral_of_nonneg (μ:=words ν h) (ae_of_all _ (fun w => pow_nonneg (non w) 300)) Integrable.of_finite (u^300)
    apply (le_div_iff₀ (pow_pos up 300)).mpr
    have sub : {w | u < F w} ⊆ {w | u^300 ≤ F w^300} := fun w hw => pow_le_pow_left₀ up.le (le_of_lt hw) _
    refine (mul_le_mul_of_nonneg_right (measureReal_mono (μ:=words ν h) sub) (pow_nonneg up.le _)).trans ?_
    rw [mul_comm];exact mk.trans (high s)
  have sub : {w | ∃ j ≤ h, ∃ θ ∈ Icc (0:ℝ) 1, (m:ℝ)^(0.06:ℝ)+u < ‖walkWindow T i (List.ofFn w) c h j θ‖} ⊆
      FullBad T i c m ∪ ⋃ s, E s := by
    intro w hw
    apply Classical.byContradiction
    intro bad
    obtain ⟨nc,ne⟩ := not_or.mp (show ¬(w ∈ FullBad T i c m ∨ w ∈ ⋃ s, E s) from bad)
    have g : SpliceOK T i ((List.ofFn w).take c) ((List.ofFn w).drop c) ((m:ℝ)^(0.06:ℝ)) := Classical.not_not.mp nc
    obtain ⟨j,hj,θ,hθ,far⟩ := hw
    apply (not_lt_of_ge (walkWindowBound T i (List.ofFn w) c h (by simpa using fit) _ u g
      (fun s => le_of_not_gt (fun e => ne (Set.mem_iUnion.mpr ⟨s,e⟩))) j hj θ hθ)) far
  refine (measureReal_mono sub).trans ((measureReal_union_le ..).trans (add_le_add splice ?_))
  exact (measureReal_iUnion_fintype_le E).trans (by simpa using Finset.sum_le_sum (s:=Finset.univ) (fun s _ => each s))

end ORRW.Theorem11.Coupling

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal NNReal BigOperators InnerProductSpace
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization GridCoupling

noncomputable def gridCount (m : ℕ) := ⌊(m:ℝ)^(0.20:ℝ)⌋₊
def gridStart (m k j : ℕ) := j*k*(m/k^2)
def gridLength (m k j : ℕ) := if j=k then m%k^2 else k*(m/k^2)

theorem lastWindowEnds (m k : ℕ) : gridStart m k k+gridLength m k k=m := by
  simp only [gridStart,gridLength,if_true,← pow_two]
  exact Nat.div_add_mod m (k^2)

private theorem windowFits (m k : ℕ) (j : Fin (k+1)) : gridStart m k j+gridLength m k j ≤ m := by
  by_cases h : j.val=k
  · rw [h,lastWindowEnds]
  have count : j.val+1 ≤ k := by have := j.isLt;omega
  have z := Nat.mul_le_mul_right (k*(m/k^2)) count
  have t := Nat.div_mul_le_self m (k^2)
  simp only [gridStart,gridLength,if_neg h]
  calc
    _ = (j.val+1)*(k*(m/k^2)) := by ring
    _ ≤ _ := z
    _ = (m/k^2)*(k^2) := by ring
    _ ≤ _ := t

private theorem windowRates (m : ℕ) (hm : 1 ≤ m) (H : ℝ) (hp : 0 ≤ H) :
    let k := gridCount m
    let u := (m:ℝ)^(0.47:ℝ)
    ∑ j : Fin (k+1), (1/(m:ℝ)^200 + H*(gridLength m k j:ℝ)^150/u^300) ≤
      (2+2*H*4^150)*(m:ℝ)^(-20.8:ℝ) := by
  intro k u
  obtain ⟨kp,k2,lcap⟩ := pieceDimensions m hm
  change ((k^2:ℕ):ℝ) ≤ (m:ℝ)^(0.40:ℝ) at k2
  change ((m/k^2:ℕ):ℝ) ≤ 4*(m:ℝ)^(0.60:ℝ) at lcap
  have mo : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have mp : 0 < (m:ℝ) := by linarith
  have kc : (k:ℝ) ≤ (m:ℝ)^(0.20:ℝ) := Nat.floor_le (Real.rpow_nonneg mp.le _)
  have num : ((k+1:ℕ):ℝ) ≤ 2*(m:ℝ)^(0.20:ℝ) := by push_cast;linarith [Real.one_le_rpow mo (by norm_num : (0:ℝ)≤0.20)]
  have lg (j : Fin (k+1)) : (gridLength m k j:ℝ) ≤ 4*(m:ℝ)^(0.80:ℝ) := by
    unfold gridLength;split
    · have h : (m%k^2:ℕ) ≤ k^2 := (Nat.mod_lt _ (pow_pos kp 2)).le
      have g : (m:ℝ)^(0.40:ℝ) ≤ (m:ℝ)^(0.80:ℝ) := Real.rpow_le_rpow_of_exponent_le mo (by norm_num)
      linarith only [show ((m%k^2:ℕ):ℝ) ≤ ((k^2:ℕ):ℝ) by exact_mod_cast h,k2,g,Real.rpow_nonneg mp.le (0.80:ℝ)]
    · push_cast
      calc
        _ ≤ (m:ℝ)^(0.20:ℝ)*(4*(m:ℝ)^(0.60:ℝ)) := mul_le_mul kc lcap (Nat.cast_nonneg _) (Real.rpow_nonneg mp.le _)
        _ = _ := by rw [mul_left_comm,← Real.rpow_add mp];norm_num
  have up : 0 < u := Real.rpow_pos_of_pos mp _
  have dom (j : Fin (k+1)) : 1/(m:ℝ)^200+H*(gridLength m k j:ℝ)^150/u^300 ≤
      1/(m:ℝ)^200+H*(4*(m:ℝ)^(0.80:ℝ))^150/u^300 := by gcongr;exact lg j
  refine (Finset.sum_le_sum (fun j _ => dom j)).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right num (by positivity)).trans ?_
  have powid (e : ℝ) (p : ℕ) : ((m:ℝ)^e)^p=(m:ℝ)^(e*p) := by rw [Real.rpow_mul mp.le,Real.rpow_natCast]
  dsimp only [u]
  rw [mul_pow,powid,powid,mul_add]
  have a : (2*(m:ℝ)^(0.20:ℝ))*(1/(m:ℝ)^200)=2*(m:ℝ)^(-199.8:ℝ) := by
    rw [← Real.rpow_natCast (m:ℝ) 200,mul_assoc,mul_one_div,← Real.rpow_sub mp];norm_num
  have b : 2*(m:ℝ)^(0.20:ℝ)*(H*(4^150*(m:ℝ)^(0.80*(150:ℝ)))/(m:ℝ)^(0.47*(300:ℝ)))=
      2*H*4^150*(m:ℝ)^(-20.8:ℝ) := by
    calc
      _ = (2*H*4^150)*(((m:ℝ)^(0.20:ℝ)*(m:ℝ)^(0.80*(150:ℝ)))/(m:ℝ)^(0.47*(300:ℝ))) := by ring
      _ = _ := by rw [← Real.rpow_add mp,← Real.rpow_sub mp];norm_num
  simp only [Nat.cast_ofNat]
  rw [a,b,add_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le mo (by norm_num : (-199.8:ℝ) ≤ -20.8)) (by norm_num : (0:ℝ) ≤ 2)) _

/-- Both oscillation estimates hold simultaneously on every coupling
with the original full-word marginal and the Brownian marginal. The
last index always denotes the remainder; it may have length zero. -/
theorem jointWindowEstimate {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L] [Fintype F]
    [MeasurableSpace L] [MeasurableSingletonClass L] {T : Table (Cell d) I L} (G : Geometry F T) (A : ℝ) (ap : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ha, 2⁻¹ ≤ a → ∀ N, Splices T (tickLaw I L a ha) N →
      ∀ m, 2 ≤ m → m ≤ N → ∀ (i : I) (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (w : Ω → Fin m → Rows I L), MeasurePreserving w P (words (tickLaw I L a ha) m) →
      ∀ (B : ℝ → Ω → Cell d), (∀ z, Continuous (fun t => B t z)) → (∀ t, Measurable (B t)) →
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ q : Fin d, ∃ v : ℝ≥0, (v:ℝ) ≤ A*|t-s| ∧
        P.map (fun z => ⟪EuclideanSpace.basisFun (Fin d) ℝ q,B t z-B s z⟫_ℝ)=gaussianReal 0 v) →
      let k := gridCount m
      let u := (m:ℝ)^(0.47:ℝ)
      let start := fun j : Fin (k+1) => gridStart m k j
      let len := fun j : Fin (k+1) => gridLength m k j
      P.real ((⋃ j, {z | ∃ r ≤ len j, ∃ θ ∈ Icc (0:ℝ) 1, (m:ℝ)^(0.06:ℝ)+u <
          ‖walkWindow T i (List.ofFn (w z)) (start j) (len j) r θ‖}) ∪
        ⋃ j, {z | ∃ t ∈ Icc (0:ℝ) 1, u < dist (B ((start j:ℝ)+(len j:ℝ)*t) z) (B (start j) z)}) ≤
        C*(m:ℝ)^(-20.8:ℝ) := by
  obtain ⟨H,hp,peak⟩ := maximumOnWords G
  let V := (Fintype.card I:ℝ)*H
  let W := 2+2*V*4^150
  let Cb := 2*((2*16*2^300)*vectorNormalMoment d 300*A^150)*4^150
  have vp : 0 ≤ V := by dsimp [V];positivity
  have wp : 0 ≤ W := by dsimp [W];positivity
  have np : 0 ≤ normalMoment 300 := integral_nonneg (fun _ => pow_nonneg (abs_nonneg _) _)
  have cp : 0 ≤ Cb := by dsimp [Cb,vectorNormalMoment];positivity
  refine ⟨W+Cb,add_nonneg wp cp,?_⟩
  intro a ha weak N splice m hm mN i Ω _ P _ w pres B cont obs law k u start len
  let ν := tickLaw I L a ha
  let exc := fun (j : Fin (k+1)) => {z : Fin m → Rows I L | ∃ r ≤ len j, ∃ θ ∈ Icc (0:ℝ) 1, (m:ℝ)^(0.06:ℝ)+u <
    ‖walkWindow T i (List.ofFn z) (start j) (len j) r θ‖}
  have each (j : Fin (k+1)) : P.real (w ⁻¹' exc j) ≤ 1/(m:ℝ)^200+V*(len j:ℝ)^150/u^300 := by
    have eqn : (words ν m).real (exc j)=P.real (w ⁻¹' exc j) := by
      rw [←pres.map_eq,measureReal_def,Measure.map_apply pres.measurable (Set.to_countable _).measurableSet];rfl
    rw [← eqn]
    have fit := windowFits m k j
    have sc : start j ≤ m := by change gridStart m k j ≤ m;omega
    have lc : len j ≤ N := by change gridLength m k j ≤ N;omega
    have h := originalWindowTail T ν i m (start j) (len j) fit u H (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<m by omega)) _)
      (splice i m (start j) sc hm mN) (fun t => peak a ha weak N splice (len j) lc t)
    exact h.trans_eq (by dsimp [V];ring)
  have wbd := (measureReal_iUnion_fintype_le (fun j => w ⁻¹' exc j)).trans (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => each j))
  have rate := windowRates m (by omega) V vp
  have bb := brownianGridAndRemainder P B cont obs A ap law m (by omega)
  refine (measureReal_union_le _ _).trans ?_
  rw [add_mul]
  exact add_le_add (wbd.trans rate) bb

end ORRW.Theorem11.Coupling

namespace ORRW.Theorem11.Coupling
#print axioms brownianGridAndRemainder
#print axioms originalWindowTail
#print axioms jointWindowEstimate
end ORRW.Theorem11.Coupling
