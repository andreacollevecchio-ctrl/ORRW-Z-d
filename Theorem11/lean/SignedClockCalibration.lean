import NearestCompactClockAssembly

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical Topology
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11.ProposalArrays ORRW.Theorem11.Coupling ORRW.Theorem11.PathMaximum ORRW.Theorem11.JumpClock
variable {d : ℕ} [NeZero d]

/-- On the signed lattice every label is active. At each observed state a
true coin forces a genuine jump, whatever the previous marking. -/
theorem signed_clock_step_bounds (a : ℝ≥0∞) (ha : a≤1) (s : State (Zd d) Unit) :
    a.toReal ≤ (tickLaw Unit (Dir d) a ha).real (jumpSet (latticeTable d) s) ∧
    (tickLaw Unit (Dir d) a ha).real (jumpSet (latticeTable d) s) ≤ 1 := by
  have edge : ∀ i l x j, latticeTable d i l = some (x,j) → (x,j) ≠ (0,i) := by
    rintro ⟨⟩ l x ⟨⟩ eq same
    exact stepVec_ne_zero l ((congrArg Prod.fst (Option.some.inj eq)).trans (congrArg Prod.fst same))
  have full : activeLabels (latticeTable d) s.2.1 = Finset.univ := by ext l;simp [activeLabels,latticeTable]
  have h := (jump_prob_ennreal (latticeTable d) edge a ha s).1
  have pn : (Fintype.card (Dir d) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [full,Finset.card_univ,ENNReal.mul_inv_cancel pn (by finiteness),one_mul] at h
  exact ⟨ENNReal.toReal_mono (measure_ne_top _ _) h,measureReal_le_one⟩

/-- Any deterministic signed-clock rate lies in [a,1]. In particular the
signed clock is exactly calibrated at the unreinforced endpoint. -/
theorem signed_clock_rate_bounds (a : ℝ≥0∞) (ha : a≤1) (θ : ℝ)
    (rate : CommonJumpRate (latticeTable d) (tickLaw Unit (Dir d) a ha) θ) :
    a.toReal ≤ θ ∧ θ≤1 := by
  let T := latticeTable d
  let ν := tickLaw Unit (Dir d) a ha
  let P := law d a ha
  let X := streamRow (d := d)
  let f := fun (n : ℕ) (ω : Stream d) => countAt T () X n ω/n
  have bounds (n : ℕ) (ω : Stream d) : 0≤f n ω ∧ f n ω≤1 := by
    have h := countAt_bounds T () X n ω
    exact ⟨div_nonneg h.1 (Nat.cast_nonneg _),div_le_one_of_le₀ h.2 (Nat.cast_nonneg _)⟩
  have lim : Tendsto (fun n => ∫ ω, f n ω ∂P) atTop (𝓝 θ) := by
    have ae : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 ((fun _ : Stream d => θ) ω)) :=
      rate.2.mono fun _ h => (h ()).1
    have conv := tendsto_integral_of_dominated_convergence (μ := P) (fun _ => (1:ℝ))
      (fun n => ((countAt_measurable T () X (fun k => measurable_pi_apply k) n).div_const (n:ℝ)).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun ω => by
        change ‖f n ω‖≤1;rw [Real.norm_eq_abs,abs_of_nonneg (bounds n ω).1];exact (bounds n ω).2) ae
    simpa [f] using conv
  have mean (n : ℕ) : (∫ ω, f n ω ∂P) = meanCount T ν () n/n := by
    rw [show (∫ ω,f n ω ∂P)=(∫ ω,countAt T () X n ω ∂P)/n from integral_div _ _]
    congr 1
    exact integral_countAt ν P X (fun k => measurable_pi_apply k) (coordinate_law ν) n
      (fun w => freshCount T () (List.ofFn w))
  have over : ∀ᶠ n : ℕ in atTop, a.toReal≤(∫ ω,f n ω ∂P) ∧ (∫ ω,f n ω ∂P)≤1 := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have pos : 0<(n:ℝ) := by exact_mod_cast hn
    have h := meanCount_rate_bounds T ν () a.toReal 1 (signed_clock_step_bounds a ha) n
    rw [mean]
    exact ⟨(le_div_iff₀ pos).mpr (by linarith [h.1]),(div_le_iff₀ pos).mpr (by linarith [h.2])⟩
  exact ⟨ge_of_tendsto lim (over.mono fun _ h => h.1),le_of_tendsto lim (over.mono fun _ h => h.2)⟩

theorem signed_clock_rate_one (θ : ℝ) (rate : CommonJumpRate (latticeTable d) (tickLaw Unit (Dir d) 1 le_rfl) θ) :
    θ=1 := by
  obtain ⟨lo,hi⟩ := signed_clock_rate_bounds 1 le_rfl θ rate
  exact le_antisymm hi (by simpa using lo)

#print axioms signed_clock_step_bounds
#print axioms signed_clock_rate_bounds
#print axioms signed_clock_rate_one
end ORRW.FreshLatticeSymmetry.NN
