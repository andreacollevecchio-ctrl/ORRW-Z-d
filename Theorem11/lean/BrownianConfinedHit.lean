import GaussianHitMass
open MeasureTheory ProbabilityTheory Finset
open scoped Classical
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.PathMaximum ORRW.Theorem11.Occupation

variable {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

/-- Confinement includes the endpoint. -/
def stayInside (B : OccupationBrownian d Ξ) (y : Cell d) (D : Set (Cell d)) (k : ℕ) :=
  {b | ∀ i ≤ k, y + B.path (i:ℝ) b ∈ D}

def hitInside (B : OccupationBrownian d Ξ) (y : Cell d) (A D : Set (Cell d)) (N : ℕ) :=
  {b | ∃ k ≤ N, y + B.path (k:ℝ) b ∈ A ∧ b ∈ stayInside B y D k}

theorem stayInside_measurable (B : OccupationBrownian d Ξ) (y : Cell d) {D : Set (Cell d)}
    (hD : MeasurableSet D) (k : ℕ) : MeasurableSet (stayInside B y D k) := by
  unfold stayInside
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    (measurable_const.add (B.measurablePath _)) hD

/-- The occupation estimate holds on every measurable report from the path up to k. -/
theorem near_after_report (B : OccupationBrownian d Ξ) (y : Cell d) (k j : ℕ)
    (G : Set (Fin (k+1) → Cell d)) (hG : MeasurableSet G)
    (E : Finset (Cell d)) {ρ : ℝ} (hρ : 0 < ρ) :
    let Z := fun b (i : Fin (k+1)) => B.path (i.val:ℝ) b
    B.law.real ((Z ⁻¹' G) ∩ nearSet B y E ρ (k+j)) ≤ gb d E.card ρ j * B.law.real (Z ⁻¹' G) := by
  intro Z
  haveI := B.probability
  let W := fun b (i : Fin (j + 1)) => B.path ((k + i.val : ℕ) : ℝ) b - B.path (k : ℝ) b
  have mz : Measurable Z := measurable_pi_lambda _ fun _ => B.measurablePath _
  have mw : Measurable W := measurable_pi_lambda _ fun _ =>
    (B.measurablePath _).sub (B.measurablePath _)
  have hi : IndepFun Z W B.law := indep_past_block B k j
  let H : Set ((Fin (k + 1) → Cell d) × (Fin (j + 1) → Cell d)) :=
    ⋃ x ∈ E, {p | ‖y + p.1 (Fin.last k) + p.2 (Fin.last j) - x‖ ≤ ρ}
  have hH : MeasurableSet H :=
    Finset.measurableSet_biUnion E (fun x _ => measurableSet_le
      ((((measurable_const.add ((measurable_pi_apply (Fin.last k)).comp measurable_fst)).add
        ((measurable_pi_apply (Fin.last j)).comp measurable_snd)).sub measurable_const).norm)
      measurable_const)
  have hc : ∀ z ∈ G, B.law.real {b | (z, W b) ∈ H} ≤ gb d E.card ρ j := by
    intro z _
    refine le_trans (measureReal_mono ?_) (nearSet_le_gb (shiftBM B k) (y + z (Fin.last k)) E hρ j)
    intro b hb
    obtain ⟨x, hx, hd⟩ := Set.mem_iUnion₂.mp hb
    refine ⟨x, hx, ?_⟩
    rw [shiftBM_path]
    have e : y + z (Fin.last k) + (B.path ((k + j : ℕ) : ℝ) b - B.path (k : ℝ) b) =
        y + z (Fin.last k) + W b (Fin.last j) := rfl
    rw [e]
    exact hd
  have main := block_upper B.law Z W mz mw hi G H hG hH (gb d E.card ρ j)
    (gb_nonneg d (Nat.cast_nonneg _) j) hc
  refine le_trans (measureReal_mono ?_) main
  rintro b ⟨pre,x,hx,hd⟩
  refine ⟨pre, Set.mem_iUnion₂.mpr ⟨x,hx,?_⟩⟩
  change ‖y + B.path k b + (B.path ((k+j:ℕ):ℝ) b - B.path k b) - x‖ ≤ ρ
  rwa [show y + B.path k b + (B.path ((k+j:ℕ):ℝ) b - B.path k b) =
    y + B.path ((k+j:ℕ):ℝ) b by abel]

theorem first_block_inside (B : OccupationBrownian d Ξ) (y : Cell d) {A D : Set (Cell d)}
    (hA : MeasurableSet A) (hD : MeasurableSet D)
    (E : Finset (Cell d)) {ρ : ℝ} (hρ : 0 < ρ) (k j : ℕ) :
    B.law.real ((firstIn B y A k ∩ stayInside B y D k) ∩ nearSet B y E ρ (k+j)) ≤
      gb d E.card ρ j * B.law.real (firstIn B y A k ∩ stayInside B y D k) := by
  let G : Set (Fin (k+1) → Cell d) := {p |
    ((∀ i : ℕ, ∀ hi : i < k, y + p ⟨i,by omega⟩ ∉ A) ∧ y + p (Fin.last k) ∈ A) ∧
    ∀ i : ℕ, ∀ hi : i ≤ k, y + p ⟨i,by omega⟩ ∈ D}
  have mg : MeasurableSet G := by
    unfold G
    simp only [Set.setOf_and,Set.setOf_forall]
    refine MeasurableSet.inter (MeasurableSet.inter ?_ ?_) ?_
    · refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi => ?_
      exact (show Measurable (fun p : Fin (k+1) → Cell d => y + p ⟨i,by omega⟩)
        from measurable_const.add (measurable_pi_apply _)) hA.compl
    · exact (measurable_const.add (measurable_pi_apply _)) hA
    · exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
        (measurable_const.add (measurable_pi_apply _)) hD
  exact near_after_report B y k j G mg E hρ

/-- Each counted visit must precede exit. Only survival through the first hit is
charged on the right, including when the first hit is at time zero. -/
theorem first_hit_inside_mass (B : OccupationBrownian d Ξ) (y : Cell d) {A D : Set (Cell d)}
    (hA : MeasurableSet A) (hD : MeasurableSet D) (E : Finset (Cell d)) {ρ : ℝ} (hρ : 0 < ρ)
    (hEA : ∀ x ∈ E, Metric.closedBall x ρ ⊆ A) (N : ℕ) :
    ∑ n ∈ range (N + 1), B.law.real (nearSet B y E ρ n ∩ stayInside B y D n) ≤
      (∑ j ∈ range (N + 1), gb d E.card ρ j) * B.law.real (hitInside B y A D N) := by
  haveI := B.probability
  set F : ℕ → ℝ := fun k => B.law.real (firstIn B y A k ∩ stayInside B y D k) with hF
  have F0 : ∀ k, 0 ≤ F k := fun k => measureReal_nonneg
  have g0 : ∀ j, 0 ≤ gb d E.card ρ j := gb_nonneg d (Nat.cast_nonneg _)
  -- each time is split at the first hit
  have each : ∀ n ∈ range (N + 1),
      B.law.real (nearSet B y E ρ n ∩ stayInside B y D n) ≤ ∑ k ∈ range (n + 1), gb d E.card ρ (n - k) * F k := by
    intro n _
    have sub : (nearSet B y E ρ n ∩ stayInside B y D n) ⊆
        ⋃ k ∈ range (n + 1), ((firstIn B y A k ∩ stayInside B y D k) ∩ nearSet B y E ρ (k + (n - k))) := by
      intro b hb
      have hin : y + B.path (n : ℝ) b ∈ A := by
        obtain ⟨x, hx, hd⟩ := hb.1
        exact hEA x hx (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hd)
      have ex : ∃ m : ℕ, y + B.path (m : ℝ) b ∈ A := ⟨n, hin⟩
      have hle : Nat.find ex ≤ n := Nat.find_min' ex hin
      refine Set.mem_iUnion₂.mpr ⟨Nat.find ex, Finset.mem_range.mpr (by omega), ?_, ?_⟩
      · exact ⟨⟨fun i hi => Nat.find_min ex hi, Nat.find_spec ex⟩,fun i hi => hb.2 i (hi.trans hle)⟩
      · rw [Nat.add_sub_of_le hle]
        exact hb.1
    calc B.law.real (nearSet B y E ρ n ∩ stayInside B y D n)
        ≤ B.law.real (⋃ k ∈ range (n + 1), ((firstIn B y A k ∩ stayInside B y D k) ∩ nearSet B y E ρ (k + (n - k)))) :=
          measureReal_mono sub
      _ ≤ ∑ k ∈ range (n + 1), B.law.real ((firstIn B y A k ∩ stayInside B y D k) ∩ nearSet B y E ρ (k + (n - k))) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ range (n + 1), gb d E.card ρ (n - k) * F k :=
          Finset.sum_le_sum (fun k _ => first_block_inside B y hA hD E hρ k (n - k))
  have swap : ∑ n ∈ range (N + 1), ∑ k ∈ range (n + 1), gb d E.card ρ (n - k) * F k =
      ∑ k ∈ range (N + 1), ∑ n ∈ Ico k (N + 1), gb d E.card ρ (n - k) * F k := by
    apply Finset.sum_comm'
    intro n k
    simp only [Finset.mem_range, Finset.mem_Ico]
    omega
  have inner : ∀ k ∈ range (N + 1),
      ∑ n ∈ Ico k (N + 1), gb d E.card ρ (n - k) * F k ≤
        (∑ j ∈ range (N + 1), gb d E.card ρ j) * F k := by
    intro k _
    rw [← Finset.sum_mul, Finset.sum_Ico_eq_sum_range]
    apply mul_le_mul_of_nonneg_right _ (F0 k)
    have e : ∀ j, gb d E.card ρ (k + j - k) = gb d E.card ρ j := fun j => by
      rw [Nat.add_sub_cancel_left]
    simp only [e]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun j _ _ => g0 j)
  have hits : ∑ k ∈ range (N + 1), F k ≤ B.law.real (hitInside B y A D N) := by
    have pd : Set.PairwiseDisjoint (↑(range (N+1)) : Set ℕ)
        (fun k => firstIn B y A k ∩ stayInside B y D k) := by
      intro k hk l hl ne
      exact (firstIn_disjoint B y A N hk hl ne).mono Set.inter_subset_left Set.inter_subset_left
    have hu := measureReal_biUnion_finset (μ := B.law) pd
      (fun k _ => (firstIn_measurable B y hA k).inter (stayInside_measurable B y hD k))
    calc ∑ k ∈ range (N + 1), F k = B.law.real (⋃ k ∈ range (N + 1), (firstIn B y A k ∩ stayInside B y D k)) := hu.symm
      _ ≤ B.law.real (hitInside B y A D N) := ?_
    refine measureReal_mono ?_
    intro b hb
    obtain ⟨k, hk, hbk⟩ := Set.mem_iUnion₂.mp hb
    exact ⟨k, by have := Finset.mem_range.mp hk; omega, hbk.1.2,hbk.2⟩
  have S0 : 0 ≤ ∑ j ∈ range (N + 1), gb d E.card ρ j := Finset.sum_nonneg (fun j _ => g0 j)
  calc ∑ n ∈ range (N + 1), B.law.real (nearSet B y E ρ n ∩ stayInside B y D n)
      ≤ ∑ n ∈ range (N + 1), ∑ k ∈ range (n + 1), gb d E.card ρ (n - k) * F k :=
        Finset.sum_le_sum each
    _ = ∑ k ∈ range (N + 1), ∑ n ∈ Ico k (N + 1), gb d E.card ρ (n - k) * F k := swap
    _ ≤ ∑ k ∈ range (N + 1), (∑ j ∈ range (N + 1), gb d E.card ρ j) * F k :=
        Finset.sum_le_sum inner
    _ = (∑ j ∈ range (N + 1), gb d E.card ρ j) * ∑ k ∈ range (N + 1), F k := by
        rw [Finset.mul_sum]
    _ ≤ (∑ j ∈ range (N + 1), gb d E.card ρ j) * B.law.real (hitInside B y A D N) :=
        mul_le_mul_of_nonneg_left hits S0

end ORRW.Theorem11.Coupling
