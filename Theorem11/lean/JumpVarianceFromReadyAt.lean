import JumpVarianceFromProposalWindows

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical BigOperators
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11.Coupling ORRW.Theorem11.ProposalArrays ORRW.Theorem11.PathMaximum
variable {d : ℕ} [NeZero d] {E : Type*} [NormedAddCommGroup E]

omit [NeZero d] in
private theorem centered_potential (e : Zd d →+ E) (inj : Function.Injective e) (Y : ℕ → Zd d) (t : ℕ) :
    ∑ x ∈ jumpTraceCells Y t, ((1+‖e x‖)⁻¹)^2 = potentialAt (traceSet (e ∘ Y) t) (e (Y t)) := by
  have one : jumpTraceCells Y t = (traceSet Y t).image (fun x => x-Y t) := by
    simp only [jumpTraceCells,traceSet,Finset.image_image,Function.comp_def]
  have two : traceSet (e ∘ Y) t = (traceSet Y t).image e := by
    simp only [traceSet,Finset.image_image,Function.comp_def]
  rw [one,two,potentialAt,Finset.sum_image (fun _ _ _ _ eq => sub_left_inj.mp eq),
    Finset.sum_image (fun _ _ _ _ eq => inj eq)]
  simp only [map_sub]

/-- Input in the project's existing ReadyAt predicate and normalization.
A finite-horizon inverse-square proposal Green bound and the ordinary
full-trace window bound suffice. The constants precede reinforcement. -/
theorem uniform_tail_of_proposal_readyAt (e : Zd d →+ E) (inj : Function.Injective e)
    (G K B : ℝ) (hG : 0≤G) (hK : 0≤K) (hB : 0≤B) (n₀ : ℕ) :
    UniformJumpTail d (fun a ha =>
      (∀ x : Zd d, ∀ N : ℕ, (∑ t ∈ Finset.range N, (law d a ha).real {ω | tickPosition ω t=x}) ≤
        G/(1+‖e x‖)^2) ∧
      (∀ m ≥ n₀, (law d a ha).real {ω | ¬∀ s, s+freshH m ≤ m →
        (7:ℝ)/10*freshH m ≤ rc (ReadyAt (e ∘ tickPosition ω) K m) s (freshH m)} ≤ B/(m:ℝ)^2)) := by
  obtain ⟨c,D,half,lt,d0,rate⟩ := uniform_tail_of_proposal_windows (d := d) (2*G*(K+1)) B
    (by positivity) hB (max n₀ 3)
  refine ⟨c,D,half,lt,d0,?_⟩
  rintro a ha low ⟨green,ordinary⟩
  apply rate a ha low
  intro n hn
  let g := fun x : Zd d => G*((1+‖e x‖)⁻¹)^2
  refine ⟨g,fun x => mul_nonneg hG (sq_nonneg _),?_,?_⟩
  · intro x
    rw [ENNReal.tsum_eq_iSup_nat]
    apply iSup_le
    intro N
    have bd := ENNReal.ofReal_le_ofReal (green x N)
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg)] at bd
    simpa [ofReal_measureReal (measure_ne_top _ _),g,div_eq_mul_inv] using bd
  · have n3 : 3 ≤ n := (le_max_right ..).trans hn
    have nr : (3:ℝ) ≤ n := by exact_mod_cast n3
    have npos : (0:ℝ)<n := by linarith
    have scale : Real.log ((3*n:ℕ):ℝ) ≤ 2*Real.log n := by
      push_cast
      rw [Real.log_mul (by norm_num) npos.ne']
      linarith [Real.log_le_log (by norm_num : (0:ℝ)<3) nr]
    have bd := ordinary (3*n) (by have := (le_max_left n₀ 3).trans hn; omega)
    apply le_trans _ (bd.trans (by
      apply div_le_div_of_nonneg_left hB (sq_pos_of_pos npos)
      push_cast; nlinarith [sq_nonneg (n:ℝ)]))
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω fail good
    apply fail
    intro s hs
    apply (good s hs).trans
    exact_mod_cast rc_mono_pred (ReadyAt (e ∘ tickPosition ω) K (3*n))
      (fun t => (∑ x ∈ jumpTraceCells (tickPosition ω) t,g x) ≤ 2*G*(K+1)*Real.log n) s (freshH (3*n)) (by
        intro t _ _ ready
        unfold ReadyAt at ready
        dsimp only [g]
        rw [← Finset.mul_sum,centered_potential e inj]
        have h1 := mul_le_mul_of_nonneg_left ready hG
        have h2 := mul_le_mul_of_nonneg_left scale (show 0≤G*(K+1) by positivity)
        simp only [Function.comp_apply] at h1
        linarith only [h1,h2])

theorem variance_rate_of_proposal_readyAt (e : Zd d →+ E) (inj : Function.Injective e)
    (G K B : ℝ) (hG : 0≤G) (hK : 0≤K) (hB : 0≤B) (n₀ : ℕ) :
    ∃ (a₀ : ℝ≥0∞) (D : ℝ), 2⁻¹≤a₀ ∧ a₀<1 ∧ 0≤D ∧
    ∀ (a : ℝ≥0∞) (ha : a≤1), a₀≤a →
      (∀ x : Zd d, ∀ N : ℕ, (∑ t ∈ Finset.range N, (law d a ha).real {ω | tickPosition ω t=x}) ≤
        G/(1+‖e x‖)^2) →
      (∀ m ≥ n₀, (law d a ha).real {ω | ¬∀ s, s+freshH m ≤ m →
        (7:ℝ)/10*freshH m ≤ rc (ReadyAt (e ∘ tickPosition ω) K m) s (freshH m)} ≤ B/(m:ℝ)^2) →
      ∃ q : ℝ, 0.9/d ≤ q ∧ q ≤ 1.1/d ∧ (a=1 → q=1/(d:ℝ)) ∧
        ∀ (n : ℕ) (k : Fin d), 1≤n → |variance d a ha n k - n*q| ≤ D*(n:ℝ)^(0.56:ℝ) := by
  obtain ⟨a₀,D,half,small,hD,rate⟩ := variance_of_uniform_jump_tail (uniform_tail_of_proposal_readyAt e inj G K B hG hK hB n₀)
  exact ⟨a₀,D,half,small,hD,fun a ha low first second => rate a ha low ⟨first,second⟩⟩

#print axioms uniform_tail_of_proposal_readyAt
#print axioms variance_rate_of_proposal_readyAt
end ORRW.FreshLatticeSymmetry.NN
