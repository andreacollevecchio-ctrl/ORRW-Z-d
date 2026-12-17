import TangentExitDrift
import TangentExitClock

open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling.TangentExit
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

/-- Average a bounded score using the product law of the past and next
increment. No conditioning on a future event is involved. -/
theorem independent_score {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ξ) [IsProbabilityMeasure μ] {P : Ξ → X} {W : Ξ → Y}
    (mp : Measurable P) (mw : Measurable W) (ind : IndepFun P W μ)
    (f : X × Y → ℝ) (mf : Measurable f) (K : ℝ) (bd : ∀ p, ‖f p‖ ≤ K)
    (avg : ∀ p, 0 ≤ ∫ w, f (p,W w) ∂μ) :
    Integrable (fun w => f (P w,W w)) μ ∧ 0 ≤ ∫ w, f (P w,W w) ∂μ := by
  have pair := mp.prodMk mw
  have law := (indepFun_iff_map_prod_eq_prod_map_map mp.aemeasurable mw.aemeasurable).mp ind
  haveI := isProbabilityMeasure_map (μ:=μ) mp.aemeasurable
  haveI := isProbabilityMeasure_map (μ:=μ) mw.aemeasurable
  have fi : Integrable f ((μ.map P).prod (μ.map W)) :=
    (integrable_const K).mono' mf.aestronglyMeasurable (ae_of_all _ bd)
  refine ⟨(integrable_const K).mono' (mf.comp pair).aestronglyMeasurable
    (ae_of_all _ fun w => bd (P w,W w)),?_⟩
  rw [← integral_map pair.aemeasurable mf.aestronglyMeasurable,law,integral_prod f fi]
  refine integral_nonneg fun p => ?_
  have sec : Measurable (fun y => f (p,y)) := mf.comp measurable_prodMk_left
  rw [integral_map mw.aemeasurable sec.aestronglyMeasurable]
  exact avg p

/-- Zero on stopped paths, otherwise the actual increment of the clipped
potential minus its guaranteed drift. -/
noncomputable def gain (B : OccupationBrownian d Ξ) (x : Cell d) (R L : ℝ)
    (m j : ℕ) (w : Ξ) : ℝ :=
  if j < clock B x R m w then
    clip L (x+B.path ((j+1:ℕ):ℝ) w) - (clip L (x+B.path j w) + 3.55)
  else 0

theorem gain_nonneg (B : OccupationBrownian d Ξ) (hd : 4 ≤ d)
    {L δ R : ℝ} (dp : 0 < δ) (room : R ≤ L-δ)
    (loss : (2*L^2/δ^4 + 2/δ^2)*(vectorNormalMoment d 4 * 1.21) ≤ 0.05)
    (x : Cell d) (m j : ℕ) :
    Integrable (gain B x R L m j) B.law ∧
    0 ≤ ∫ w, gain B x R L m j w ∂B.law := by
  haveI := B.probability
  let P := fun w (i : Fin (j+1)) => B.path i.val w
  let W := fun w => (shiftBM B j).path 1 w
  have mp : Measurable P := measurable_pi_lambda _ fun i => B.measurablePath _
  have mw : Measurable W := (shiftBM B j).measurablePath _
  have ind : IndepFun P W B.law := by
    have h := (indep_past_block B j 1).comp measurable_id (measurable_pi_apply (Fin.last 1))
    have eq (w) : W w = B.path ((j+1:ℕ):ℝ) w - B.path j w := by
      simpa only [Nat.cast_one] using shiftBM_path B j 1 w
    rw [show W = fun w => B.path ((j+1:ℕ):ℝ) w - B.path j w from funext eq]
    exact h
  let G : Set (Fin (j+1) → Cell d) := {p | j < m ∧ ∀ i, ‖x+p i‖ < R}
  have mg : MeasurableSet G := by
    unfold G
    simp only [setOf_and,setOf_forall]
    exact MeasurableSet.inter (MeasurableSet.const _) (MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_const.add (measurable_pi_apply _)).norm measurable_const)
  let Y := fun p : (Fin (j+1) → Cell d) × Cell d => x+p.1 (Fin.last j)
  let f := fun p : (Fin (j+1) → Cell d) × Cell d =>
    if p.1 ∈ G then clip L (Y p+p.2) - (clip L (Y p)+3.55) else 0
  have my : Measurable Y :=
    measurable_const.add ((measurable_pi_apply _).comp measurable_fst)
  have mf : Measurable f := Measurable.ite (measurable_fst mg)
    (((measurable_clip L).comp (my.add measurable_snd)).sub
      (((measurable_clip L).comp my).add measurable_const)) measurable_const
  have bd (p) : ‖f p‖ ≤ L^2+3.55 := by
    unfold f
    split
    · rw [Real.norm_eq_abs,abs_le]
      obtain ⟨a,b⟩ := clip_bounds L (Y p+p.2)
      obtain ⟨c,d'⟩ := clip_bounds L (Y p)
      constructor <;> linarith only [a,b,c,d']
    · rw [norm_zero]; positivity
  have avg (p) : 0 ≤ ∫ w, f (p,W w) ∂B.law := by
    by_cases hp : p ∈ G
    · let y := x+p (Fin.last j)
      have inside : ‖y‖ ≤ L-δ := (hp.2 (Fin.last j)).le.trans room
      have cond := clipped_drift (shiftBM B j) hd dp loss y inside
      have integ : Integrable (fun w => clip L (y+W w)) B.law :=
        integrable_clip L (measurable_const.add mw)
      simp only [f,hp,if_true,Y]
      change 0 ≤ ∫ w, clip L (y+W w) - (clip L y + 3.55) ∂B.law
      rw [integral_sub integ (integrable_const _),integral_const,measureReal_univ_eq_one,
        one_smul,sub_nonneg]
      exact cond
    · simp [f,hp]
  have same : gain B x R L m j = fun w => f (P w,W w) := by
    funext w
    have live : P w ∈ G ↔ j < clock B x R m w := by
      rw [clock_live]
      exact and_congr_right'
        ⟨fun h i hi => h ⟨i,Nat.lt_succ_of_le hi⟩,fun h i => h _ (Nat.le_of_lt_succ i.isLt)⟩
    have next : x+P w (Fin.last j)+W w = x+B.path ((j+1:ℕ):ℝ) w := by
      have e : W w = B.path ((j+1:ℕ):ℝ) w - B.path j w := by
        simpa only [Nat.cast_one] using shiftBM_path B j 1 w
      rw [e]
      simp only [P,Fin.val_last]
      abel
    simp only [gain,f,live,Y,next]
    rfl
  rw [same]
  exact independent_score B.law mp mw ind f mf _ bd avg

end ORRW.Theorem11.Coupling.TangentExit
