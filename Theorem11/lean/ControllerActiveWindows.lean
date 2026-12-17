import LongReadyWindows

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization
variable {d : ℕ} {L : Type*}

open private ORRW.Theorem11.Coupling.active_next ORRW.Theorem11.Coupling.active_zero from HalfIdleReadyClock

/-- Each interval in the active word lifts to a padded interval at least as long,
with both endpoints observed in the supplied word. -/
theorem active_interval_lift (p : List (Rows Unit (L×Bool))) (u v : ℕ)
    (fit : u+v≤(activeProposals p).length) :
    ∃ s h, s+h≤p.length ∧ v≤h ∧ activeClock p s=u ∧ activeClock p (s+h)=u+v := by
  let c := activeClock p
  have step (t : ℕ) : c (t+1)=c t ∨ c (t+1)=c t+1 := ORRW.Theorem11.Coupling.active_next p t
  have first : c 0=0 := ORRW.Theorem11.Coupling.active_zero p
  have hit (n w : ℕ) (le : w≤c n) : ∃ t≤n,c t=w := by
    induction n with
    | zero => exact ⟨0,le_rfl,by omega⟩
    | succ n ih =>
      by_cases small : w≤c n
      · obtain ⟨t,ht,eq⟩ := ih small
        exact ⟨t,by omega,eq⟩
      · exact ⟨n+1,le_rfl,by rcases step n with same | one <;> omega⟩
  have growth (s h : ℕ) : c (s+h) ≤ c s + h := by
    induction h with
    | zero => simp
    | succ h ih => rw [←Nat.add_assoc]; rcases step (s+h) with e | e <;> omega
  have last : c p.length=(activeProposals p).length := by simp [c,activeClock]
  obtain ⟨t,ht,et⟩ := hit p.length (u+v) (by omega)
  obtain ⟨s,hs,es⟩ := hit t u (by omega)
  have endEq : s+(t-s)=t := by omega
  have g := growth s (t-s)
  rw [endEq] at g
  exact ⟨s,t-s,by omega,by omega,es,by rwa [endEq]⟩

variable [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]

/-- Apply the fair gates to a simultaneous padded-window estimate. -/
theorem active_windows_of_padded_ready {T : Table (Cell d) Unit L}
    (m : ℕ) (a : ℝ≥0∞) (ha : a≤1) (K : ℝ)
    (controller : (iid (tickLaw Unit (L×Bool) a ha) m).real
      {w | ¬∀ b h, 25*freshh (freshB m)≤h → b+h≤m →
        (18:ℝ)/25*h ≤ rc (ReadyAt (pos (halfIdleTable T) () (List.ofFn w)) K m) b h} ≤ (m:ℝ)^(-1000:ℝ)) :
      ∀ H : ℕ, 25*freshh (freshB m) ≤ H →
      (iid (tickLaw Unit (L×Bool) a ha) m).real {w |
        let q := activeProposals (List.ofFn w)
        ∃ u v, H≤v ∧ u+v≤q.length ∧
          (rc (ReadyAt (pos T () q) K m) u v : ℝ) < 7/10*v} ≤
        (m:ℝ)^(-1000:ℝ) + (m+1:ℝ)^2*(2*Real.exp (-(H:ℝ)/20000)) := by
  intro H tile
  let ν := tickLaw Unit (L×Bool) a ha
  let μ := iid ν m
  let Base := {w : Fin m → Rows Unit (L×Bool) | ¬∀ b h, 25*freshh (freshB m)≤h → b+h≤m →
    (18:ℝ)/25*h ≤ rc (ReadyAt (pos (halfIdleTable T) () (List.ofFn w)) K m) b h}
  let B := fun (i : Fin (m+1) × Fin (m+1)) => {w : Fin m → Rows Unit (L×Bool) |
    let s := i.1.val
    let h := i.2.val
    let p := List.ofFn w
    let c := activeClock p
    H≤h ∧ s+h≤m ∧ (18:ℝ)/25*h ≤ rc (ReadyAt (pos (halfIdleTable T) () p) K m) s h ∧
      (rc (ReadyAt (pos T () (activeProposals p)) K m) (c s) (c (s+h)-c s) : ℝ) <
        7/10*((c (s+h)-c s : ℕ):ℝ)}
  have each (i : Fin (m+1) × Fin (m+1)) : μ.real (B i) ≤ 2*Real.exp (-(H:ℝ)/20000) := by
    by_cases ok : H ≤ i.2.val ∧ i.1.val+i.2.val ≤ m
    · have sub := compressed_ready_window_bound T a ha K m m i.1.val i.2.val ok.2
      apply le_trans (measureReal_mono (fun w (mem : w ∈ B i) => mem.2.2) (measure_ne_top _ _))
      apply sub.trans
      gcongr
      exact_mod_cast ok.1
    · have empty : B i = ∅ := Set.eq_empty_iff_forall_not_mem.mpr (fun w mem => ok ⟨mem.1,mem.2.1⟩)
      rw [empty,measureReal_empty]
      positivity
  apply le_trans (b := μ.real (Base ∪ ⋃ i, B i))
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro w ⟨u,v,minimal,fit,bad⟩
    by_cases exc : w ∈ Base
    · exact Or.inl exc
    · have ctrl := Classical.not_not.mp exc
      obtain ⟨s,h,endFit,large,start,stop⟩ := active_interval_lift (List.ofFn w) u v fit
      rw [List.length_ofFn] at endFit
      refine Or.inr (Set.mem_iUnion.mpr ⟨(⟨s,by omega⟩,⟨h,by omega⟩),minimal.trans large,endFit,
        ctrl s h ((tile.trans minimal).trans large) endFit,?_⟩)
      simpa only [start,stop,Nat.add_sub_cancel_left] using bad
  · apply (measureReal_union_le _ _).trans
    apply add_le_add controller
    apply (measureReal_iUnion_fintype_le B).trans
    exact (Finset.sum_le_sum (fun i _ => each i)).trans_eq (by simp [pow_two,mul_assoc])

/-- Simultaneous full-trace readiness on the compressed word. The child
estimate applies to the actual half-idle table. Only one controller failure
event is charged, regardless of the number and positions of tested windows. -/
theorem active_windows_of_padded_child {T : Table (Cell d) Unit L}
    (e : Cell d ≃L[ℝ] Cell d) (lat : TableInLattice (halfIdleTable T) e) (hd : 1 ≤ d)
    (J : ℝ) (hJ : 0 ≤ J) (step : ∀ r z, ‖(tick (halfIdleTable T) r z).1-z.1‖ ≤ J)
    (K Cv : ℝ) (hK : 0 ≤ K) (hCv : 0 < Cv) :
    ∀ᶠ m : ℕ in atTop, ∀ (a : ℝ≥0∞) (ha : a≤1),
      SpliceChildAt (halfIdleTable T) (tickLaw Unit (L×Bool) a ha) m K Cv →
      ∀ H : ℕ, 25*freshh (freshB m) ≤ H →
      (iid (tickLaw Unit (L×Bool) a ha) m).real {w |
        let q := activeProposals (List.ofFn w)
        ∃ u v, H≤v ∧ u+v≤q.length ∧
          (rc (ReadyAt (pos T () q) K m) u v : ℝ) < 7/10*v} ≤
        (m:ℝ)^(-1000:ℝ) + (m+1:ℝ)^2*(2*Real.exp (-(H:ℝ)/20000)) := by
  filter_upwards [long_ready_windows_of_child_estimates e lat hd J hJ step K Cv hK hCv] with m controller
  intro a ha child
  exact active_windows_of_padded_ready m a ha K (controller _ child ())

#print axioms active_windows_of_padded_ready
#print axioms active_interval_lift
#print axioms active_windows_of_padded_child
end ORRW.Theorem11.Coupling
