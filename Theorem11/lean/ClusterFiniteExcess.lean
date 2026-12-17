import ClusterTwoRejects

/-! At a positive atom with two forward edges old and two live suffix ticks,
the exact weak predicate fails at m=4 for the padded 16-label table. -/
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum ORRW.ControllerWindowPredicates ORRW.PolicyRecord
open ORRW.Theorem11.Occupation ORRW.ParentWindowTiling
variable {d : ℕ} {L : Type*} [Fintype L] [Nonempty L] [MeasurableSpace L]
  [MeasurableSingletonClass L]

theorem two_rejections_refute_weak
    (T : Table (Cell d) Unit L) (l : L) (u : Cell d)
    (edge : T () l = some (u,())) (normu : ‖u‖ = 1)
    (card : Fintype.card L = 16)
    (R N : ℕ) (c : Cell d) (C : Conc (Cell d))
    (P : CoverPolicy T () R N c C)
    (Tstop : (Fin (N+1+(hScale (R:ℝ)+1)) → Rows Unit L) → ℕ)
    (region : Set (Cell d)) (r e : ℕ)
    (w : Fin (N+1+(hScale (R:ℝ)+1)) → Rows Unit L)
    (fit : e+2 ≤ N+1+(hScale (R:ℝ)+1))
    (hm : r^2 ≤ 4) (hmR : 4 ≤ 4*R^2)
    (live : e < Tstop w) (start : policyPath T () R N c C P w e ∈ region)
    (mass : (words (tickLaw Unit L (1/2) (by norm_num)) (N+1+(hScale (R:ℝ)+1)))
      (stoppedProposalHistory (fun _ => e) ⁻¹' {stoppedProposalHistory (fun _ => e) w}) ≠ 0)
    (first : s(((0:Cell d),()),(u,())) ∈ (policyAt P ((List.ofFn w).take e)).1.2.2)
    (second : s((u,()),(u+u,())) ∈ (policyAt P ((List.ofFn w).take e)).1.2.2)
    (survives : ∀ v ∈ stoppedProposalHistory (fun _ => e) ⁻¹' {stoppedProposalHistory (fun _ => e) w},
      proposalSuffix e 2 fit v = (fun _ => falseRow l) →
      e+2 ≤ Tstop v ∧ ∀ k < 2, policyPath T () R N c C P v (e+k) ∈ region) :
    ¬ PolicyOffsetRetryWeak T () R N c C P (tickLaw Unit L (1/2) (by norm_num)) Tstop region r := by
  let M := N+1+(hScale (R:ℝ)+1)
  let ν := tickLaw Unit L (1/2) (by norm_num)
  let σ : (Fin M → Rows Unit L) → ℕ := fun _ => e
  let A := stoppedProposalHistory σ ⁻¹' {stoppedProposalHistory σ w}
  let Q := ProbabilityTheory.cond (words ν M) A
  have hmass : words ν M A ≠ 0 := mass
  haveI : IsProbabilityMeasure Q := cond_isProbabilityMeasure hmass
  let b : Fin 2 → Rows Unit L := fun _ => falseRow l
  let E := proposalSuffix e 2 fit ⁻¹' {b}
  have hstop : ProposalStoppingRule σ := fun _ _ _ => rfl
  have slaw := stoppedSuffixLaw ν σ hstop w fit hmass
  have massE : Q E = (iid ν 2) {b} := by
    change Q (proposalSuffix e 2 fit ⁻¹' {b}) = _
    rw [← Measure.map_apply slaw.measurable (measurableSet_singleton _), slaw.map_eq]
  have singleton_eq : ({b} : Set (Fin 2 → Rows Unit L)) = Set.pi Set.univ (fun _ => {falseRow l}) := by
    ext v
    simp only [Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h j => congrFun h j, fun h => funext h⟩
  have rowmass : ν {falseRow l} = 1/32 := by
    unfold ν falseRow
    rw [singleton_unit_tickLaw]
    norm_num [card]
    rw [← ENNReal.mul_inv (by norm_num) (by norm_num)]
    norm_num
  have massEreal : Q.real E = 1/1024 := by
    rw [Measure.real, massE, singleton_eq, show iid ν 2 = Measure.pi (fun _ : Fin 2 => ν) from rfl,
      Measure.pi_pi]
    simp [rowmass, ENNReal.toReal_pow]
    norm_num
  have incl : A ∩ E ⊆ weakRetryExcess T () R N c C P Tstop region σ w 4 := by
    rintro v ⟨hv,he⟩
    have hv' : proposalSuffix e 2 fit v = b := he
    obtain ⟨ht,hr⟩ := survives v hv hv'
    refine ⟨hv,2,by norm_num,ht,hr,?_⟩
    have take : ((List.ofFn v).drop e).take 2 = [falseRow l,falseRow l] := by
      rw [suffix_take v e 2 fit,hv']
      simp [b,List.ofFn_succ]
    let z := (policyAt P ((List.ofFn w).take e)).1
    have zeq : z = (z.1,(),z.2.2) := by rcases z with ⟨x,⟨⟩,ms⟩; rfl
    have disp := two_rejections_offset T l z.1 u z.2.2 edge first second
    rw [← zeq] at disp
    have eq : recordedOffset T z ((List.ofFn v).drop e) 2 =
        recordedOffset T z [falseRow l,falseRow l] 2 := by
      unfold recordedOffset pos
      rw [take]
      rfl
    change (4:ℝ)^(0.49:ℝ) < ‖recordedOffset T z ((List.ofFn v).drop e) 2‖
    rw [eq,disp,← two_smul ℝ u,norm_smul,normu]
    simpa using two_rejections_threshold
  have qint : Q.real (A ∩ E) = Q.real E := by
    change (Q (A ∩ E)).toReal = (Q E).toReal
    exact congrArg ENNReal.toReal (cond_inter_self (Set.to_countable A).measurableSet E (words ν M))
  intro weak
  have bound := (policyOffsetRetryWeak_iff_excess T () R N c C P ν Tstop region r).mp weak
    σ (occupationStop_const _ e) w live start hmass 4 hm hmR
  have hle := (measureReal_mono (μ := Q) incl).trans bound
  rw [qint,massEreal] at hle
  have hlt : (4:ℝ)^(-7:ℝ) < 1/1024 := by
    rw [Real.rpow_neg (by norm_num : 0 ≤ (4:ℝ))]
    norm_num
  exact (not_lt_of_ge hle) hlt

end ORRW.Theorem11.Coupling
