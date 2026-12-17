import TangentAtoms
open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling.OuterEntrance
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerTriggers ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
open ORRW.InnerHitContinuation
namespace Tangent
theorem search_cost (a p : ℝ) (ha : 1 ≤ a) (hp : a^(-0.0001:ℝ) ≤ p) :
    (((hScale a + ⌈(a^(0.999:ℝ))^2⌉₊ : ℕ):ℝ) / a^2) ≤ 4 * (p * (a^(0.999:ℝ)/a)) := by
  have e : 0 < a := by linarith
  have h1 := ceil_rpow_le ha (by norm_num : (0:ℝ) ≤ 0.04)
  have h2 := ceil_le_two (one_le_pow₀ (Real.one_le_rpow ha (by norm_num : (0:ℝ) ≤ 0.999)) (n:=2))
  have sm : a^(0.04:ℝ) ≤ (a^(0.999:ℝ))^2 := by
    rw [← Real.rpow_mul_natCast e.le]
    exact Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
  have key : a^(0.999:ℝ) ≤ p*a := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hp e.le)
    rw [← Real.rpow_add_one e.ne']
    exact Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
  rw [div_le_iff₀ (by positivity : 0 < a^2)]
  unfold hScale
  rw [Nat.cast_add]
  have eq : 4 * (p * (a^(0.999:ℝ)/a))*a^2 = 4*(p*a)*a^(0.999:ℝ) := by field_simp; ring
  rw [eq]
  linarith only [h1,h2,sm,mul_le_mul_of_nonneg_right key (Real.rpow_nonneg e.le (0.999:ℝ))]
end Tangent
namespace Family
open Tangent
variable {d : ℕ} {I L : Type*} {T : Table (Cell d) I L} {i : I} {R N : ℕ} {x : Cell d}
    (f : Family d) (P : CoverPolicy T i R N x (f.tests R x))
    {U : Finset (Cell d)} {n : ℕ} (point : Cell d → Fin n → Cell d)
    (l : f.ListId U (Fin n) f.g.holes (2*f.g.holes+2))
local notation "W" => Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L
local notation "D" => f.test P U (Prod.fst l)
local notation "E" => f.scale R (Prod.fst l)
local notation "valU" => (fun j : U => (Subtype.val j))
local notation "ptU" => (fun j : U => point (Subtype.val j))
local notation "Y" => absoluteCell P
local notation "r" => (↑(E) : ℝ)
local notation "B" => ((r)^(0.999:ℝ))
local notation "mB" => (⌈(B)^2⌉₊)
variable (A₀ : ℝ) (b : f.WeightConstants)
local notation "q" => f.schedule P point l A₀ (WeightConstants.c₀ b)
local notation "L₀" => (ORRW.ControllerTriggers.Test.spend (D))
local notation "M₀" => (visitCap f.Cv R)
variable (tm : f.Timing P point l A₀ b)
local notation "X" => f.observedList P point l A₀ b tm
local notation "Z" => f.observedInner P point l A₀ b tm
local notation "G" => f.gateTime P point l A₀ b tm
variable [Fintype I] [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
local notation "passed" => f.entrancePass P point l A₀ b tm
local notation "delay" => f.remainder P point l A₀ b tm

set_option maxHeartbeats 1400000 in
theorem entrance_moments (μ : Measure (W)) [IsProbabilityMeasure μ] (hc : b.c ≤ 1) (hC : 4 ≤ b.C)
    (j : ℕ) (u : W) (live : (X).start j u < (X).kill u)
    (pos : μ (histAtom ((X).start j) u) ≠ 0)
    (tube : r^(-0.0001:ℝ) ≤ (cond μ (histAtom ((X).start j) u)).real ((passed) j))
    (crossing : ∀ v, (X).history j v = (X).history j u →
      (G) j v < ((Z) j).hit v → μ (histAtom ((G) j) v) ≠ 0 →
      let ρ := cond μ (histAtom ((G) j) v)
      (∫ w, (delay) j w ∂ρ) ≤ (b.C-4)*(B/r) ∧
      b.c*(B/r) ≤ ρ.real ((Z) j).occurred) :
    let ν := cond μ (histAtom ((X).start j) u)
    let θ := ν.real ((passed) j) * (B/r)
    0 ≤ θ ∧ (∫ w, (X).duration j w / r^2 ∂ν) ≤ b.C*θ ∧
      b.c*θ ≤ ν.real ((Z) j).occurred := by
  intro ν θ
  let S := histAtom ((X).start j) u
  let Gd := (passed) j
  let Hit := ((Z) j).occurred
  let h := stoppedProposalHistory ((G) j)
  haveI : IsProbabilityMeasure ν := cond_isProbabilityMeasure pos
  have sub (v) (hv : v ∈ S) : h ⁻¹' {h v} ⊆ S := fun w hw =>
    ((f.gate_facts P point l A₀ b tm j v w hw).1.trans (show (X).history j v = (X).history j u from hv))
  have ep : 0 < r := zero_lt_one.trans_le tm.scale
  have hc1 : b.c*(B/r) ≤ 1 := mul_le_one₀ hc (by positivity)
    ((div_le_one ep).mpr ((Real.rpow_le_rpow_of_exponent_le tm.scale
      (by norm_num : (0.999:ℝ) ≤ 1)).trans (Real.rpow_one _).le))
  have keys (v) (hv : v ∈ S) (nz : μ (histAtom ((G) j) v) ≠ 0) :
      let ρ := cond μ (histAtom ((G) j) v)
      (∫ w, (delay) j w ∂ρ) ≤ (∫ w, Gd.indicator (fun _ => (b.C-4)*(B/r)) w ∂ρ) ∧
      (∫ w, Gd.indicator (fun _ => b.c*(B/r)) w ∂ρ) ≤ ∫ w, Hit.indicator (fun _ => (1:ℝ)) w ∂ρ := by
    intro ρ
    haveI : IsProbabilityMeasure ρ := cond_isProbabilityMeasure nz
    have iff (w) (hw : w ∈ histAtom ((G) j) v) : w ∈ Gd ↔ v ∈ Gd :=
      or_congr (f.gate_facts P point l A₀ b tm j v w hw).2.1
        (f.gate_facts P point l A₀ b tm j v w hw).2.2
    have past (no : ¬ (G) j v < ((Z) j).hit v) : (∫ w, (delay) j w ∂ρ) = 0 := by
      have hz : ∀ᵐ w ∂ρ, (delay) j w = 0 := by
        filter_upwards [ae_cond_mem (μ:=μ) (Set.to_countable (histAtom ((G) j) v)).measurableSet] with w hw
        have le := not_lt.mp (mt (f.gate_facts P point l A₀ b tm j v w hw).2.1.mp no)
        simp [remainder,Nat.sub_eq_zero_of_le le]
      rw [integral_congr_ae hz,integral_zero]
    by_cases good : v ∈ Gd
    · have all : histAtom ((G) j) v ⊆ Gd := fun w hw => (iff w hw).mpr good
      unfold ρ
      rw [event_on_atom μ nz all,event_on_atom μ nz all]
      by_cases go : (G) j v < ((Z) j).hit v
      · rw [indicator_mean,mul_one]
        exact crossing v hv go nz
      · have inc : histAtom ((G) j) v ⊆ Hit := by
          intro w hw
          have killed := (f.gate_facts P point l A₀ b tm j v w hw).2.2.mpr (good.resolve_left go)
          have hl := f.live_on P point l A₀ b tm j u w live (sub v hv hw)
          have late := killed.trans (f.gate_order P point l A₀ b tm j w).2.1
          exact ⟨hl.trans_le late,Or.inl late⟩
        rw [event_on_atom μ nz inc]
        exact ⟨(past go).le.trans (mul_nonneg (sub_nonneg.mpr hC) (by positivity)),hc1⟩
    · have off : ∀ w ∈ histAtom ((G) j) v, w ∉ Gd := fun w hw => mt (iff w hw).mp good
      unfold ρ
      rw [event_off_atom μ off,event_off_atom μ off,indicator_mean,mul_one]
      exact ⟨(past (fun h => good (Or.inl h))).le,measureReal_nonneg⟩
  have upper := mix_integrals μ S pos h sub ((delay) j)
    (Gd.indicator (fun _ => (b.C-4)*(B/r))) (fun v hv nz => (keys v hv nz).1)
  have lower := mix_integrals μ S pos h sub (Gd.indicator (fun _ => b.c*(B/r)))
    (Hit.indicator (fun _ => (1:ℝ))) (fun v hv nz => (keys v hv nz).2)
  rw [indicator_mean] at upper
  rw [indicator_mean,indicator_mean,mul_one] at lower
  have start := search_cost r _ tm.scale tube
  refine ⟨mul_nonneg measureReal_nonneg (by positivity),?_,?_⟩
  · have split : ∀ᵐ w ∂ν, (X).duration j w/r^2 ≤
        ((hScale r + mB : ℕ):ℝ)/r^2 + (delay) j w := by
      filter_upwards [ae_cond_mem (μ:=μ) (Set.to_countable S).measurableSet] with w hw
      exact f.duration_split P point l A₀ b tm j w (f.live_on P point l A₀ b tm j u w live hw)
    apply (integral_mono_ae Integrable.of_finite Integrable.of_finite split).trans
    rw [integral_add Integrable.of_finite Integrable.of_finite,integral_const,
      show ν.real Set.univ = 1 by simp [Measure.real],one_smul]
    apply (add_le_add start upper).trans
    exact le_of_eq (by unfold θ ν Gd S; ring)
  · exact le_trans (le_of_eq (by unfold θ ν; ring)) lower
end Family
end ORRW.Theorem11.Coupling.OuterEntrance

