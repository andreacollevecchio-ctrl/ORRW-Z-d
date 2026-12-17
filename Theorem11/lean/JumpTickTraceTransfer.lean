import JumpClockWindowBound

open Filter Set ProbabilityTheory MeasureTheory
open scoped ENNReal Classical BigOperators
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11.Coupling ORRW.Theorem11.ProposalArrays ORRW.Theorem11.PathMaximum
variable {d : ℕ}

/-- The trace accumulated up to the current proposal tick includes the vertices visited
at all previous genuine jumps. Count distinct cells and center them at the current cell. -/
def tickTraceWindows (g : Zd d → ℝ) (n L : ℕ) (V : ℝ) (Y : ℕ → Zd d) : Prop :=
  ∀ s ≤ 2*n, (7:ℝ)/10 * L ≤ rc (fun t => (∑ x ∈ jumpTraceCells Y t, g x) ≤ V) s L

private theorem rc_bad_count (P : ℕ → Prop) (b h : ℕ) :
    rc P b h + ((Finset.range h).filter (fun k => ¬P (b+k))).card = h := by
  unfold rc
  rw [Finset.card_filter,←Finset.sum_add_distrib]
  calc _ = ∑ _ ∈ Finset.range h, 1 := Finset.sum_congr rfl (fun k _ => by by_cases hh : P (b+k) <;> simp [hh])
       _ = _ := by simp

private theorem transfer_clock (g : Zd d → ℝ) (g0 : ∀ x, 0 ≤ g x) (n H L : ℕ)
    (fit : 3*L ≤ 4*H) (V : ℝ) (Y : ℕ → Zd d) (c : ℕ → ℕ) (strict : StrictMono c)
    (last : c n ≤ 2*n) (short : ∀ b, b+H≤n → c (b+H) ≤ c b+L)
    (good : tickTraceWindows g n L V Y) : traceWindows g n H V (Y ∘ c) := by
  let P := fun t => (∑ x ∈ jumpTraceCells Y t,g x) ≤ V
  let Q := fun j => (∑ x ∈ jumpTraceCells (Y ∘ c) j,g x) ≤ V
  have lift (j) (h : P (c j)) : Q j := by
    apply le_trans _ h
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => g0 x)
    intro x hx
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨c k,Finset.mem_range.mpr (by
      have h1 := strict.monotone (Nat.le_of_lt_succ (Finset.mem_range.mp hk)); omega),rfl⟩
  intro b bfit
  have ok := good (c b) ((strict.monotone ((Nat.le_add_right b H).trans bfit)).trans last)
  have small := short b bfit
  have bad : ((Finset.range H).filter (fun i => ¬Q (b+i))).card ≤
      ((Finset.range L).filter (fun j => ¬P (c b+j))).card := by
    apply Finset.card_le_card_of_injOn (fun i => c (b+i) - c b)
    · intro i hi
      obtain ⟨hi,fail⟩ := Finset.mem_filter.mp hi
      have lo := strict.monotone (Nat.le_add_right b i)
      have up := strict (Nat.add_lt_add_left (Finset.mem_range.mp hi) b)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩
      rw [Nat.add_sub_of_le lo]; exact fun h => fail (lift _ h)
    · intro i _ j _ eq
      have lo := strict.monotone (Nat.le_add_right b i)
      have lo' := strict.monotone (Nat.le_add_right b j)
      have same : c (b+i) = c (b+j) := by change c (b+i)-c b = c (b+j)-c b at eq; omega
      exact Nat.add_left_cancel (strict.injective same)
  have count : H + rc P (c b) L ≤ L + rc Q b H := by
    have main := rc_bad_count P (c b) L
    have jump := rc_bad_count Q b H
    omega
  have countR : (H:ℝ) + rc P (c b) L ≤ L + rc Q b H := by exact_mod_cast count
  have fitR : 3*(L:ℝ) ≤ 4*H := by exact_mod_cast fit
  change (7:ℝ)/10 * L ≤ rc P (c b) L at ok
  change (3:ℝ)/5 * H ≤ rc Q b H
  linarith

variable [NeZero d]
noncomputable def tickPosition (ω : Stream d) (t : ℕ) : Zd d :=
  (run (latticeTable d) (start0 d) (prefixRows ω t)).1

set_option maxHeartbeats 1000000 in
/-- Transfer a proposal-clock trace estimate to the genuine jump clock.
The two explicit error terms bound the probability of long waiting times. -/
theorem jump_trace_from_tick_trace (a : ℝ≥0∞) (ha : a≤1) (ap : 0<a)
    (g : Zd d → ℝ) (g0 : ∀ x, 0 ≤ g x) (n H L : ℕ) (fit : 3*L ≤ 4*H) (V : ℝ) :
    (law d a ha).real {ω | ¬traceWindows g n H V (fun k => Wpos d k ω)} ≤
    (law d a ha).real {ω | ¬tickTraceWindows g n L V (tickPosition ω)} +
      ((2:ℝ)^(2*n)*(1-a.toReal)^(2*n+1-n) +
        ((2*n+1:ℕ):ℝ)*((2:ℝ)^L*(1-a.toReal)^(L+1-H))) := by
  let P := law d a ha
  let T := latticeTable d
  let s := start0 d
  let A := {ω : Stream d | ¬tickTraceWindows g n L V (tickPosition ω)}
  let B := {ω : Stream d | ¬shortJumpWindows n H L ω}
  have inc : ∀ᵐ ω ∂P, ¬traceWindows g n H V (fun k => Wpos d k ω) → ω ∈ A ∪ B := by
    filter_upwards [jump_times_finite a ha ap] with ω all
    intro bad
    by_contra outside
    have ok : tickTraceWindows g n L V (tickPosition ω) := Classical.not_not.mp (fun h => outside (Or.inl h))
    have clock : shortJumpWindows n H L ω := Classical.not_not.mp (fun h => outside (Or.inr h))
    have atCut (k) : jcAt T s ω (cut k ω) = k :=
      le_antisymm (jcAt_genTime_le (all s k)) (genTime_spec (all s k)).1
    have strict : StrictMono (fun k => cut k ω) := by
      intro x y xy
      have le : cut x ω ≤ cut y ω := Nat.sInf_le (s := {t | x ≤ jcAt T s ω t})
        (by change x ≤ jcAt T s ω (cut y ω); rw [atCut]; omega)
      exact lt_of_le_of_ne le (fun e => xy.ne (by change cut x ω = cut y ω at e; rw [← atCut x,e,atCut]))
    have pos : (fun k => Wpos d k ω) = tickPosition ω ∘ (fun k => cut k ω) := by
      funext k
      simp only [Wpos,genState,if_pos (all s k),Function.comp_apply,tickPosition,cut,s,T]
    apply bad
    rw [pos]
    exact transfer_clock g g0 n H L fit V _ _ strict clock.1 clock.2 ok
  apply (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae inc)).trans
  exact (measureReal_union_le A B).trans (add_le_add_left (shortJumpWindows_bound a ha ap n H L) _)

#print axioms jump_trace_from_tick_trace
end ORRW.FreshLatticeSymmetry.NN
