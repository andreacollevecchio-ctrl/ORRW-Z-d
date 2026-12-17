import JumpTrajectoryLaw
import JumpWindowVariance

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal BigOperators
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11.ProposalArrays ORRW.Theorem11.Coupling ORRW.Theorem11.PathMaximum
open ORRW.Theorem11.GridCoupling.GenuineJump
variable {d : ℕ}

private theorem mark_endpoint_visited (w : List (Choices d)) :
    ∀ e ∈ (jumpRun (0,∅) w).2, ∀ x ∈ e,
      ∃ k ≤ w.length, (jumpRun (0,∅) (w.take k)).1 = x := by
  induction w using List.reverseRecOn with
  | nil => simp [jumpRun]
  | append_singleton w r ih =>
    intro e he x hx
    let s := jumpRun (0,∅) w
    have step : jumpRun (0,∅) (w++[r]) = jumpStep s r := by simp [jumpRun,s,List.foldl_append]
    have old (mem : e∈s.2) : ∃ k ≤ (w++[r]).length, (jumpRun (0,∅) ((w++[r]).take k)).1=x := by
      obtain ⟨k,hk,pos⟩ := ih e mem x hx
      exact ⟨k,by simp; omega,by rwa [List.take_append_of_le_length hk]⟩
    rw [step] at he
    cases accept : r (fun u => decide (edgeFrom s.1 u ∈ s.2)) with
    | none => exact old (by simpa [jumpStep,accept] using he)
    | some u =>
      have mem : e=edgeFrom s.1 u ∨ e∈s.2 := by simpa [jumpStep,accept] using he
      rcases mem with rfl | prev
      · rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact ⟨w.length,by simp,by rw [List.take_left]⟩
        · refine ⟨(w++[r]).length,le_rfl,?_⟩
          rw [List.take_length,step]; simp [jumpStep,accept]
      · exact old prev

/-- Distinct positions visited through t, translated so the current position is zero. -/
def jumpTraceCells (X : ℕ → Zd d) (t : ℕ) : Finset (Zd d) :=
  (Finset.range (t+1)).image (fun k => X k-X t)

private theorem trace_covers (w : List (Choices d)) (t : ℕ) (x : Zd d) (u : Dir d)
    (h : edgeFrom x u ∈ recenteredMarks (jumpRun (0,∅) (w.take t))) :
    x ∈ jumpTraceCells (fun k => (jumpRun (0,∅) (w.take k)).1) t := by
  obtain ⟨e,he,eq⟩ := Finset.mem_image.mp h
  have mem : x ∈ Sym2.map (fun y => y-(jumpRun (0,∅) (w.take t)).1) e := by
    rw [eq]; exact Sym2.mem_iff.mpr (Or.inl rfl)
  obtain ⟨y,hy,rfl⟩ := Sym2.mem_map.mp mem
  obtain ⟨k,hk,hit⟩ := mark_endpoint_visited (w.take t) e he y hy
  have kt : k ≤ t := hk.trans (List.length_take_le ..)
  rw [List.take_take,Nat.min_eq_left kt] at hit
  exact Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (by omega),by simp only [hit]⟩

def traceWindows (g : Zd d → ℝ) (n H : ℕ) (V : ℝ) (X : ℕ → Zd d) : Prop :=
  ∀ b, b+H ≤ n → (3:ℝ)/5 * H ≤ rc (fun t => (∑ x ∈ jumpTraceCells X t, g x) ≤ V) b H

private theorem extend_congr (g : Zd d → ℝ) {n H : ℕ} {V : ℝ} {X Y : ℕ → Zd d}
    (eq : ∀ k ≤ n, X k = Y k) : traceWindows g n H V X ↔ traceWindows g n H V Y := by
  have same (t : ℕ) (ht : t≤n) : jumpTraceCells X t = jumpTraceCells Y t := by
    apply Finset.image_congr
    intro k hk
    change X k - X t = Y k - Y t
    rw [eq t ht,eq k (by have := Finset.mem_range.mp hk; omega)]
  have eqrc (b : ℕ) (hb : b+H≤n) : rc (fun t => (∑ x ∈ jumpTraceCells X t, g x) ≤ V) b H =
      rc (fun t => (∑ x ∈ jumpTraceCells Y t, g x) ≤ V) b H := by
    unfold rc
    apply Finset.sum_congr rfl
    intro k hk
    simp only [same (b+k) (by have := Finset.mem_range.mp hk; omega)]
  constructor <;> intro good b hb
  · rw [←eqrc b hb]; exact good b hb
  · rw [eqrc b hb]; exact good b hb

variable [NeZero d]

set_option maxHeartbeats 1200000 in
/-- A Green bound and a trace estimate for the chronological jump path
supply the exceptional-window estimate on the iid choice representation. -/
theorem single_window_bound_of_trace (a : ℝ≥0∞) (ha : a≤1) (ap : 0<a)
    (n H : ℕ) (V : ℝ) (g : Zd d → ℝ)
    (green : ∀ x, (∑ t ∈ Finset.range n, (law d a ha).real {ω | Wpos d t ω=x}) ≤ g x) :
    (iid (choiceLaw (d := d) a ha) n).real
      {w | ¬singleJumpWindows a ha n H V (List.ofFn w)} ≤
    (law d a ha).real {ω | ¬traceWindows g n H V (fun k => Wpos d k ω)} := by
  let path := fun (w : Fin n → Choices d) k => (jumpRun (0,∅) ((List.ofFn w).take k)).1
  let bad := {X : Fin (n+1) → Zd d | ¬traceWindows g n H V (fun k => X ⟨min k n,by omega⟩)}
  have eq := congrArg ENNReal.toReal ((choice_trajectory_law (d := d) a ha ap n).measure_mem_eq
    (Set.to_countable bad).measurableSet)
  have extn (X : ℕ → Zd d) : traceWindows g n H V (fun k => X (min k n)) ↔ traceWindows g n H V X :=
    extend_congr g (fun k hk => by rw [Nat.min_eq_left hk])
  have physical : (fun (ω : Stream d) (t : Fin (n+1)) => Wpos d t.val ω) ⁻¹' bad =
      {ω | ¬traceWindows g n H V (fun k => Wpos d k ω)} := by
    ext ω; change (¬traceWindows g n H V (fun k => Wpos d (min k n) ω)) ↔ _
    exact not_congr (extn (fun k => Wpos d k ω))
  rw [physical] at eq
  apply le_trans _ eq.le
  apply measureReal_mono _ (measure_ne_top _ _)
  intro w fail win
  apply fail
  have good := (extn (path w)).mp win
  intro b hb
  have bn : b+H ≤ n := by simpa using hb
  apply (good b bn).trans
  exact_mod_cast rc_mono_pred (fun t => (∑ x ∈ jumpTraceCells (path w) t, g x) ≤ V)
    (fun t => siteReady a ha n V (jumpRun (0,∅) ((List.ofFn w).take t))) b H (by
      intro t _ _ h
      exact ⟨jumpTraceCells (path w) t,trace_covers (List.ofFn w) t,(Finset.sum_le_sum (fun x _ => green x)).trans h⟩)

#print axioms single_window_bound_of_trace
end ORRW.FreshLatticeSymmetry.NN
