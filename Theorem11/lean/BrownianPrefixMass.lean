import BrownianCoarseHit
import BrownianLebesgueReversal
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
open Filter
/-- The initial event G can include both confinement and avoidance.
The tail event includes its first hit. -/
def visitGrid (A D : Set (Cell d)) (n : ℕ) : Set (Fin (n+1) → Cell d) :=
  {z | ∃ j : ℕ, ∃ hj : j ≤ n, z ⟨j,by omega⟩ ∈ A ∧
        ∀ i : ℕ, ∀ hi : i ≤ j, z ⟨i,by omega⟩ ∈ D}

theorem measurable_visitGrid {A D : Set (Cell d)} (hA : MeasurableSet A)
    (hD : MeasurableSet D) (n : ℕ) : MeasurableSet (visitGrid A D n) := by
  unfold visitGrid
  simp only [Set.setOf_exists, Set.setOf_and, Set.setOf_forall]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun hj =>
    MeasurableSet.inter ((measurable_pi_apply _) hA)
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi => (measurable_pi_apply _) hD)

variable {Ξ : Type} [MeasurableSpace Ξ]

noncomputable def gridFrom (B : OccupationBrownian d Ξ) (y : Cell d) (k n : ℕ) (z : Ξ)
    (j : Fin (n+1)) : Cell d := y + B.path ((k+j.val:ℕ):ℝ) z

theorem hit_after_prefix (B : OccupationBrownian d Ξ) (y : Cell d) (k n : ℕ)
    {A D : Set (Cell d)} (hA : MeasurableSet A) (hD : MeasurableSet D)
    {G : Set (Fin (k+1) → Cell d)} (hG : MeasurableSet G)
    (p : ℝ) (hp : 0 ≤ p)
    (success : ∀ x ∈ G, p ≤ (shiftBM B k).law.real
      (hitInside (shiftBM B k) (x (Fin.last k)) A D n)) :
    p * B.law.real (gridFrom B y 0 k ⁻¹' G) ≤
      B.law.real ((gridFrom B y 0 k ⁻¹' G) ∩ (gridFrom B y k n ⁻¹' visitGrid A D n)) := by
  haveI := B.probability
  let Z := gridFrom B y 0 k
  let W := fun b (i : Fin (n+1)) => B.path ((k+i.val:ℕ):ℝ) b - B.path (k:ℝ) b
  have mz : Measurable Z := measurable_pi_lambda _ fun _ => measurable_const.add (B.measurablePath _)
  have mw : Measurable W := measurable_pi_lambda _ fun _ =>
    (B.measurablePath _).sub (B.measurablePath _)
  have ind : IndepFun Z W B.law := by
    have add : Measurable (fun x : Fin (k+1) → Cell d => fun i => y + x i) :=
      measurable_pi_lambda _ fun _ => measurable_const.add (measurable_pi_apply _)
    unfold Z gridFrom
    simpa only [W,Nat.zero_add,Function.comp_def,id_eq] using
      (indep_past_block B k n).comp add measurable_id
  let next := fun p : (Fin (k+1) → Cell d) × (Fin (n+1) → Cell d) =>
    fun j => p.1 (Fin.last k) + p.2 j
  have mn : Measurable next := measurable_pi_lambda _ fun j =>
    ((measurable_pi_apply (Fin.last k)).comp measurable_fst).add ((measurable_pi_apply j).comp measurable_snd)
  have tail (x) (hx : x ∈ G) :
      p ≤ B.law.real {z | (x,W z) ∈ next ⁻¹' visitGrid A D n} := by
    have eq : W = fun z (j : Fin (n+1)) => (shiftBM B k).path (j.val:ℝ) z := by
      funext z j
      exact (shiftBM_path B k j.val z).symm
    rw [eq]
    refine (success x hx).trans (measureReal_mono (μ:=B.law) ?_)
    rintro z ⟨j,hj,hit,live⟩
    exact ⟨j,hj,hit,live⟩
  have low := markov_step B.law Z W mz mw ind G _ hG (mn (measurable_visitGrid hA hD n)) p hp tail
  refine low.trans (measureReal_mono ?_)
  rintro z ⟨pre,post⟩
  refine ⟨pre,?_⟩
  have eq : gridFrom B y k n z = next (Z z,W z) := by
    funext j
    simp only [next,Z,gridFrom,Nat.zero_add,W,Fin.val_last]
    abel
  exact show gridFrom B y k n z ∈ visitGrid A D n from eq.symm ▸
    (show next (Z z,W z) ∈ visitGrid A D n from post)

/-- Integrated hit mass from any measurable collection of successful initial
histories ending inside the 0.7R ball. The prefix law is kept intact. -/
theorem coarse_integrated_hit (hd : 4 ≤ d) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ᶠ R : ℕ in atTop,
      ∀ (Ξ : Type) [MeasurableSpace Ξ] (B : OccupationBrownian d Ξ) (c : Cell d)
        (A : Set (Cell d)), MeasurableSet A →
        ∀ E : Finset (Cell d), E.Nonempty → (∀ x ∈ E, dist x c ≤ 1.4*R) →
        ∀ ρ : ℝ, 1 ≤ ρ → ρ ≤ η*R →
        (∀ x ∈ E, ∀ x' ∈ E, x ≠ x' → 2*ρ < dist x x') →
        (∀ x ∈ E, Metric.closedBall x ρ ⊆ A) →
        ∀ k : ℕ, ∀ G : Set (Fin (k+1) → Cell d), MeasurableSet G →
        (∀ x ∈ G, dist (x (Fin.last k)) c ≤ 0.7*R) →
          ENNReal.ofReal (C * (E.card:ℝ)^(1-2/(d:ℝ)) * (ρ/R)^(d-2)) *
            (∫⁻ y, B.law (gridFrom B y 0 k ⁻¹' G) ∂volume) ≤
          ∫⁻ y, B.law ((gridFrom B y 0 k ⁻¹' G) ∩ (gridFrom B y k (R^2/2) ⁻¹'
            visitGrid A (Metric.closedBall c (1.6*R)) (R^2/2))) ∂volume := by
  obtain ⟨η,C,ep,cp,ev⟩ := coarse_hit_inside hd
  refine ⟨η,C,ep,cp,?_⟩
  filter_upwards [ev] with R good
  intro Ω _ B c A hA E hE loc ρ one small sep sub k G mg endpt
  haveI := B.probability
  let p := C * (E.card:ℝ)^(1-2/(d:ℝ)) * (ρ/R)^(d-2)
  have hp : 0 ≤ p := by
    have : 0 < ρ := by linarith
    unfold p
    positivity
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  have low := hit_after_prefix B y k (R^2/2) hA (measurableSet_closedBall (x:=c) (ε:=1.6*R))
    mg p hp (fun x hx => good Ω (shiftBM B k) c _ (endpt x hx) A hA E hE loc ρ one small sep sub)
  have bound := ENNReal.ofReal_le_ofReal low
  rw [ENNReal.ofReal_mul hp,measureReal_def,measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_toReal (measure_ne_top _ _)] at bound
  exact bound
end ORRW.Theorem11.Coupling
