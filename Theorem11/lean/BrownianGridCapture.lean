import BrownianWindowHit
import BrownianPrefixMass
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- A first hit at k is retained at the next block endpoint with probability
at least one half, even when k is zero or the last tick. -/
theorem first_hit_grid_capture (B : OccupationBrownian d Ξ) (hd : 1 ≤ d)
    (w : Cell d) (h K : ℕ) (hK : 1 ≤ K) {b : ℝ} (hb : 0 < b)
    (fit : (K:ℝ) ≤ b^2 / (9*(d:ℝ)^2)) :
    B.law {z | ∃ i : ℕ, i ≤ h ∧ ‖B.path i z - w‖ ≤ b} ≤
      2 * ∑ j ∈ Finset.range (h/K+1),
        B.law {z | ‖B.path ((K*(j+1):ℕ):ℝ) z - w‖ ≤ 2*b} := by
  haveI := B.probability
  let D := fun k => Ek B w 0 b k ∩ Gk B K b k
  let G := fun j : ℕ => {z | ‖B.path ((K*(j+1):ℕ):ℝ) z - w‖ ≤ 2*b}
  have cov : {z | ∃ i : ℕ, i ≤ h ∧ ‖B.path i z - w‖ ≤ b} ⊆
      ⋃ k ∈ Finset.range (h+1), Ek B w 0 b k := by
    rintro z ⟨i,hi,hit⟩
    have hx : ∃ k : ℕ, ‖B.path k z - w‖ ≤ b := ⟨i,hit⟩
    exact Set.mem_iUnion₂.mpr ⟨Nat.find hx,Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Nat.find_min' hx hit).trans hi)),Nat.find_spec hx,
      fun l _ hl => not_le.mp (Nat.find_min hx hl)⟩
  have keep (k : ℕ) : B.law (Ek B w 0 b k) ≤ 2 * B.law (D k) := by
    have p := prob_Gk B hd hb K hK fit k
    have q : 1 ≤ 2 * B.law (Gk B K b k) := by
      have r := ENNReal.ofReal_le_ofReal (show (1:ℝ) ≤ 2 * B.law.real (Gk B K b k) by linarith)
      rw [ENNReal.ofReal_one, ENNReal.ofReal_mul (by norm_num),measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)] at r
      simpa using r
    unfold D
    rw [indep_E_G, mul_left_comm]
    exact le_mul_of_one_le_right' q
  have disj : (↑(Finset.range (h+1)) : Set ℕ).PairwiseDisjoint D := by
    intro i _ k _ ne
    refine Set.disjoint_left.mpr ?_
    intro z hi hk
    rcases Nat.lt_or_gt_of_ne ne with lt|lt
    · exact (not_lt.mpr hi.1.1) (hk.1.2 i (Nat.zero_le _) lt)
    · exact (not_lt.mpr hk.1.1) (hi.1.2 k (Nat.zero_le _) lt)
  have sub : (⋃ k ∈ Finset.range (h+1), D k) ⊆ ⋃ j ∈ Finset.range (h/K+1), G j := by
    intro z hz
    obtain ⟨k,hk,e,g⟩ := Set.mem_iUnion₂.mp hz
    have le : k ≤ h := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    refine Set.mem_iUnion₂.mpr ⟨k/K,Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right le)),?_⟩
    have eq : K*(k/K+1) = k + (K-k%K) := by
      rw [Nat.mul_add,Nat.mul_one]
      have := Nat.div_add_mod k K
      have := Nat.mod_lt k hK
      omega
    change ‖B.path ((K*(k/K+1):ℕ):ℝ) z - w‖ ≤ 2*b
    rw [eq]
    have t := dist_triangle (B.path ((k+(K-k%K):ℕ):ℝ) z) (B.path (k:ℝ) z) w
    simp only [dist_eq_norm] at t
    exact t.trans ((add_le_add (g _ (Nat.sub_le _ _)) e.1).trans_eq (two_mul b).symm)
  refine (measure_mono cov).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum (fun k _ => keep k)).trans ?_
  rw [← Finset.mul_sum, ← measure_biUnion_finset disj
    (fun k _ => (measurableSet_Ek B w 0 b k).inter (measurableSet_Gk B K b k))]
  exact mul_le_mul' le_rfl ((measure_mono sub).trans (measure_biUnion_finset_le _ _))
end ORRW.Theorem11.Coupling
