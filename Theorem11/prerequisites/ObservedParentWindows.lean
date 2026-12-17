import ObservedRowController
import ParentWindowVisitBound

/-! Realize the row-reading controller as a function of the chronological input word. -/
namespace ORRW.ObservedRowController
open Filter MeasureTheory ORRW.ChildRestriction ORRW.ParentWindowVisitBound
open ORRW.Theorem11.ProposalArrays ORRW.Theorem11.Occupation ORRW.Theorem11.Coupling
open scoped Classical
variable {G I L Ξ : Type*} [AddCommGroup G]
variable (M : SetupR G I L Ξ) (ξ : Ξ) (s₀ : St G I)

noncomputable def chronological (p : List (Rows I L)) : DSR G I L :=
  p.foldl (fun d r => stepDR M ξ (fun _ => r) (fun _ => r) d) ⟨s₀,0,0,[],[]⟩

theorem chronological_append (p : List (Rows I L)) (r : Rows I L) :
    chronological M ξ s₀ (p ++ [r]) =
      stepDR M ξ (fun _ => r) (fun _ => r) (chronological M ξ s₀ p) := by
  simp [chronological, List.foldl_append]

/-- The entire state, both counters and both histories agree for arbitrary input streams. -/
theorem chronological_drive (inS outS : ℕ → Rows I L) (t : ℕ) :
    chronological M ξ s₀ (driveR M ξ inS outS s₀ t).rows = driveR M ξ inS outS s₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [driveR_succ]
    let d := driveR M ξ inS outS s₀ t
    change chronological M ξ s₀ (stepDR M ξ inS outS d).rows = stepDR M ξ inS outS d
    change chronological M ξ s₀ d.rows = d at ih
    by_cases inside : d.s.1 ∈ M.child <;>
      simp only [stepDR, inside, if_true, if_false, chronological_append, ih]

/-- Before exit the chronological controller takes the actual marked walk tick. -/
theorem chronological_step (p : List (Rows I L)) (r : Rows I L)
    (inside : (tick M.T r (chronological M ξ s₀ p).s).1 ∈ M.parent) :
    (chronological M ξ s₀ (p ++ [r])).s = tick M.T r (chronological M ξ s₀ p).s := by
  rw [chronological_append]
  by_cases hc : (chronological M ξ s₀ p).s.1 ∈ M.child <;> simp [stepDR, hc, inside]

/-- Apply the parent window estimate to the same state that driveR produces on its
consumed word. The domain buffer may be obtained from buffer_of_step_bound. -/
theorem observed_parent_budget [Fintype I] [Fintype L] [MeasurableSpace L]
    (ν : Measure (Rows I L)) {C0 P R : ℝ} (budget : ParentBudget M.T ν C0 P R)
    (N : ℕ) (B : Set G) (cap : (Fin (N+(ORRW.ParentWindowTiling.hScale R+1)) → Rows I L) → ℕ)
    (inside : ∀ z : St G I, z.1 ∈ B → ∀ q : List (Rows I L),
      q.length ≤ ORRW.ParentWindowTiling.hScale R → (run M.T z q).1 ∈ M.parent)
    (Trig Fail : Set (Fin (N+(ORRW.ParentWindowTiling.hScale R+1)) → Rows I L))
    (hTrig : (iid ν _).real Trig ≤ 3 * R ^ (-(P+5)))
    (hFail : Fail ⊆ Trig ∪ ⋃ k ∈ Finset.range ⌈C0 * R^2 * Real.log R⌉₊,
      windowFail (fun p => (chronological M ξ s₀ p).s) B N (ORRW.ParentWindowTiling.hScale R) k cap) :
    (iid ν _).real Fail ≤ R ^ (-P) :=
  budget N _ M.parent B cap (chronological_step M ξ s₀) inside Trig Fail hTrig hFail

section Geometry
open ORRW.ParentWindowTiling
variable {V : Type*} [NormedAddCommGroup V] [Fintype I] [Fintype L]

/-- Finiteness of the label table bounds every displacement, uniformly in the marks. -/
theorem finite_step_bound (T : Table V I L) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ r z, dist (tick T r z).1 z.1 ≤ J := by
  classical
  let b := fun p : I × L => (T p.1 p.2).elim 0 (fun v => ‖v.1‖)
  have nn : ∀ p, 0 ≤ b p := by
    intro p
    dsimp [b]
    cases T p.1 p.2 <;> simp
  refine ⟨∑ p, b p, Finset.sum_nonneg (fun p _ => nn p), ?_⟩
  rintro r ⟨x,i,m⟩
  have bd := Finset.single_le_sum (f := b) (fun p _ => nn p) (Finset.mem_univ (i,(r i).1))
  unfold tick localTick
  cases e : T i (r i).1 with
  | none => simpa [b,e] using bd
  | some v =>
    obtain ⟨g,j⟩ := v
    simp only [e]
    split_ifs
    · simpa [b,e,dist_eq_norm] using bd
    · simpa using (nn _).trans bd

/-- All ordinary windows starting in the R-ball remain inside the 1.01R-ball at
large scales. The cutoff depends only on the finite displacement table. -/
theorem ordinary_window_buffer (T : Table V I L) :
    ∀ᶠ R : ℝ in atTop, ∀ c : V, ∀ z : St V I, z.1 ∈ Metric.ball c R →
      ∀ q : List (Rows I L), q.length ≤ hScale R → (run T z q).1 ∈ Metric.ball c (1.01*R) := by
  obtain ⟨J,hJ,step⟩ := finite_step_bound T
  have grow := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.96)).eventually
    (eventually_ge_atTop (200*J))
  filter_upwards [grow,eventually_ge_atTop (1:ℝ)] with R hg hR
  have pos : 0 < R := by linarith
  have eq : R^(0.04:ℝ) * R^(0.96:ℝ) = R := by
    rw [← Real.rpow_add pos]
    norm_num
  have bound : (hScale R:ℝ)*J ≤ 0.01*R := by
    have t := mul_le_mul_of_nonneg_left hg (Real.rpow_nonneg pos.le (0.04:ℝ))
    have u := mul_le_mul_of_nonneg_right (ceil_rpow_le hR (by norm_num : (0:ℝ)≤0.04)) hJ
    change (hScale R:ℝ)*J ≤ _ at u
    nlinarith only [t,u,eq]
  intro c
  apply buffer_of_step_bound T _ _ _ J hJ step
  intro x hx y hy
  exact (dist_triangle y x c).trans_lt (by
    change dist x c < R at hx
    change dist y x ≤ (hScale R:ℝ)*J at hy
    linarith)

end Geometry

open ORRW.ParentWindowTiling ORRW.Theorem11.JumpClock.PeriodicGraph
open scoped ENNReal

/-- Uniform bound for the k-th ordinary window on the same chronological controller.
Neither the start index k nor the reinforcement enters the large-scale cutoff. -/
theorem periodic_observed_window {d : ℕ} (hd : 3 ≤ d) {K : Type*} [Fintype K] [Nonempty K]
    (g : SimpleGraph ((Fin d → ℤ) × K)) [g.LocallyFinite] (hc : g.Connected)
    (ht : TranslationInvariant g) (A : ℝ) :
    letI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    let Λ := ofSimpleGraph g hc
    letI : NeZero (2 * Λ.Δ) := ⟨Λ.two_Δ_ne_zero⟩
    ∀ᶠ R : ℝ in atTop, ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 1/2 ≤ a.toReal →
      ∀ (M : SetupR (Fin d → ℤ) K (Fin (2*Λ.Δ)) Ξ), M.T = Λ.table →
      ∀ (ξ : Ξ) (s₀ : St (Fin d → ℤ) K) (c : Fin d → ℤ), Metric.ball c (1.01*R) ⊆ M.parent →
      ∀ (N k : ℕ) (cap : (Fin (N+(hScale R+1)) → Rows K (Fin (2*Λ.Δ))) → ℕ),
      (iid (tickLaw K (Fin (2*Λ.Δ)) a ha) _).real
        (windowFail (fun p => (chronological M ξ s₀ p).s) (Metric.ball c R) N (hScale R) k cap)
        ≤ (hScale R:ℝ)^(-A) := by
  letI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let Λ := ofSimpleGraph g hc
  letI : NeZero (2*Λ.Δ) := ⟨Λ.two_Δ_ne_zero⟩
  filter_upwards [periodic_window_site hd g hc ht A, ordinary_window_buffer Λ.table] with R site geom
  intro a ha half M eq ξ s₀ c domain N k cap
  apply window_bound M.T _ M.parent _ N (hScale R) (chronological_step M ξ s₀)
  · intro z hz q hq
    rw [eq]
    exact domain (geom c z hz q hq)
  · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  · rw [eq]
    exact site a ha half

/-- The actual row-reading controller on a periodic graph, with ordinary windows in
the R-ball and a parent domain containing the concentric 1.01R-ball. Only the trigger
probability and the deterministic cover of the failure event enter the budget. -/
theorem periodic_observed_parent {d : ℕ} (hd : 3 ≤ d) {K : Type*} [Fintype K] [Nonempty K]
    (g : SimpleGraph ((Fin d → ℤ) × K)) [g.LocallyFinite] (hc : g.Connected)
    (ht : TranslationInvariant g) (C0 P : ℝ) (hC0 : 0 ≤ C0) (hP : 0 ≤ P) :
    letI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    let Λ := ofSimpleGraph g hc
    letI : NeZero (2 * Λ.Δ) := ⟨Λ.two_Δ_ne_zero⟩
    ∀ᶠ R : ℝ in atTop, ∀ (a : ℝ≥0∞) (ha : a ≤ 1), 1/2 ≤ a.toReal →
      ∀ (M : SetupR (Fin d → ℤ) K (Fin (2*Λ.Δ)) Ξ), M.T = Λ.table →
      ∀ (ξ : Ξ) (s₀ : St (Fin d → ℤ) K) (c : Fin d → ℤ), Metric.ball c (1.01*R) ⊆ M.parent →
      ∀ (N : ℕ) (cap : (Fin (N+(hScale R+1)) → Rows K (Fin (2*Λ.Δ))) → ℕ)
        (Trig Fail : Set (Fin (N+(hScale R+1)) → Rows K (Fin (2*Λ.Δ)))),
      let μ := iid (tickLaw K (Fin (2*Λ.Δ)) a ha) (N+(hScale R+1))
      μ.real Trig ≤ 3 * R ^ (-(P+5)) →
      Fail ⊆ Trig ∪ ⋃ k ∈ Finset.range ⌈C0 * R^2 * Real.log R⌉₊,
        windowFail (fun p => (chronological M ξ s₀ p).s) (Metric.ball c R) N (hScale R) k cap →
      μ.real Fail ≤ R ^ (-P) := by
  letI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let Λ := ofSimpleGraph g hc
  letI : NeZero (2*Λ.Δ) := ⟨Λ.two_Δ_ne_zero⟩
  filter_upwards [periodic_parent_budget hd g hc ht C0 P hC0 hP, ordinary_window_buffer Λ.table]
    with R budget geom
  intro a ha half M eq ξ s₀ c domain N cap Trig Fail μ hTrig hFail
  apply observed_parent_budget M ξ s₀ _ (eq.symm ▸ budget a ha half) N _ cap _ Trig Fail hTrig hFail
  intro z hz q hq
  rw [eq]
  exact domain (geom c z hz q hq)

#print axioms periodic_observed_window
#print axioms periodic_observed_parent
#print axioms ordinary_window_buffer
#print axioms chronological_drive
#print axioms observed_parent_budget
end ORRW.ObservedRowController
