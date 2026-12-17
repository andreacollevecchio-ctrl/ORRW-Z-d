import HalfIdleGreenComparison
import ClockStartingType

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical Topology
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum JumpClock
open private ORRW.Theorem11.Coupling.flip_gate_law from HalfIdleGreenComparison
variable {G L : Type*} [AddCommGroup G]

private theorem gated_count {A : Type*} (T : Table G Unit L) (s : State G Unit)
    (p : List A) (g : A → Bool) (w : A → Rows Unit L) :
    jumpCount (halfIdleTable T) s (p.map fun j => gateRow (g j) (w j)) =
    jumpCount T s ((p.filter g).map w) := by
  induction p generalizing s with
  | nil => rfl
  | cons j p ih =>
    cases ok : g j <;> simp [ok,jumpCount,tick_gate,ih,jump]

variable [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]

noncomputable def clockMoment (T : Table G Unit L) (a : ℝ≥0∞) (ha : a≤1) (n : ℕ) (z : ℝ) :=
  ∫ w, (freshCount T () (List.ofFn w)-z)^2 ∂iid (tickLaw Unit L a ha) n

private theorem prefix_moment (T : Table G Unit L) (a : ℝ≥0∞) (ha : a≤1) (z : ℝ)
    {k n : ℕ} (le : k≤n) :
    (∫ w, (freshCount T () ((List.ofFn w).take k)-z)^2 ∂iid (tickLaw Unit L a ha) n) =
    clockMoment T a ha k z := by
  let F := fun w : Fin k → Rows Unit L => (freshCount T () (List.ofFn w)-z)^2
  have mp : MeasurePreserving (fun (w : Fin n → Rows Unit L) (j : Fin k) => w (Fin.castLE le j))
      (iid (tickLaw Unit L a ha) n) (iid (tickLaw Unit L a ha) k) := selectRows _ (Fin.castLEEmb le)
  change _ = ∫ w, F w ∂_
  rw [← mp.map_eq,integral_map mp.measurable.aemeasurable (measurable_of_countable F).aestronglyMeasurable]
  congr 1
  funext w
  have eq : (List.ofFn w).take k = List.ofFn (fun j : Fin k => w (Fin.castLE le j)) := by
    apply List.ext_getElem <;> simp [Nat.min_eq_left le]
  rw [eq]

private theorem gate_moment (T : Table G Unit L) (a : ℝ≥0∞) (ha : a≤1) (z : ℝ)
    {n : ℕ} (g : Fin n → Bool) :
    (∫ w, (freshCount (halfIdleTable T) () (List.ofFn fun j => gateRow (g j) (w j))-z)^2
      ∂iid (tickLaw Unit L a ha) n) = clockMoment T a ha ((List.finRange n).filter g).length z := by
  let active := (List.finRange n).filter g
  let pick : Fin active.length ↪ Fin n := ⟨active.get,fun _ _ eq =>
    ((List.nodup_finRange n).filter g).get_inj_iff.mp eq⟩
  have mp : MeasurePreserving (fun (w : Fin n → Rows Unit L) (j : Fin active.length) => w (pick j))
      (iid (tickLaw Unit L a ha) n) (iid (tickLaw Unit L a ha) active.length) := selectRows _ pick
  let F := fun w : Fin active.length → Rows Unit L => (freshCount T () (List.ofFn w)-z)^2
  change _ = ∫ w,F w ∂_
  rw [← mp.map_eq,integral_map mp.measurable.aemeasurable (measurable_of_countable F).aestronglyMeasurable]
  congr 1
  funext w
  have e := gated_count T (0,(),∅) (List.finRange n) g w
  have right : active.map w = List.ofFn (fun j => w (pick j)) := by
    apply List.ext_getElem <;> simp [pick]
  change (↑(jumpCount _ _ _)-z)^2 = (↑(jumpCount _ _ _)-z)^2
  rw [show (List.ofFn fun j => gateRow (g j) (w j)) = (List.finRange n).map (fun j => gateRow (g j) (w j)) by simp [List.finRange,Function.comp_def],e,right]

omit [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L] in
private theorem prefix_count_mono (T : Table G Unit L) (w : List (Rows Unit L)) (k j : ℕ) (h : k≤j) :
    freshCount T () (w.take k) ≤ freshCount T () (w.take j) := by
  change (jumpCount _ _ _ : ℝ) ≤ ↑(jumpCount _ _ _)
  exact_mod_cast (show jumpCount T (0,(),∅) (w.take k) ≤ jumpCount T (0,(),∅) (w.take j) by
    conv_rhs => rw [← List.take_append_drop k (w.take j),jumpCount_append,List.take_take,Nat.min_eq_left h]
    omega)

/-- Complementing a fair gate schedule brackets the ungated count at n by
the two prefix counts. The estimate holds for any real centering constant. -/
theorem clockMoment_of_halfIdle (T : Table G Unit L) (a : ℝ≥0∞) (ha : a≤1) (k : ℕ) (z : ℝ) :
    clockMoment T a ha k z ≤ 2*clockMoment (halfIdleTable T) a ha (2*k) z := by
  let n := 2*k
  let cost := fun w : Fin n → Rows Unit (L×Bool) => (freshCount (halfIdleTable T) () (List.ofFn w)-z)^2
  let F := fun g : Fin n → Bool => ∫ w,cost (fun j => gateRow (g j) (w j)) ∂iid (tickLaw Unit L a ha) n
  have pair (g : Fin n → Bool) : clockMoment T a ha k z ≤ F g + F (fun j => !g j) := by
    let u := ((List.finRange n).filter g).length
    let v := ((List.finRange n).filter fun j => !g j).length
    have sum : n=u+v := by simpa [u,v] using List.length_eq_length_filter_add (l := List.finRange n) g
    change _ ≤ (∫ _, _ ∂_) + ∫ _,_ ∂_
    rw [gate_moment,gate_moment,← prefix_moment T a ha z (show u≤n by omega),
      ← prefix_moment T a ha z (show v≤n by omega),← prefix_moment T a ha z (show k≤n by dsimp [n];omega),
      ← integral_add Integrable.of_finite Integrable.of_finite]
    apply integral_mono Integrable.of_finite Integrable.of_finite
    intro w
    let c := fun j => freshCount T () ((List.ofFn w).take j)
    have mono : Monotone c := fun _ _ h => prefix_count_mono T _ _ _ h
    change (c k-z)^2 ≤ (c u-z)^2 + (c v-z)^2
    have bound (p q : ℕ) (lo : p≤k) (hi : k≤q) : (c k-z)^2 ≤ (c p-z)^2+(c q-z)^2 := by
      by_cases neg : c k ≤ z
      · nlinarith [mul_nonneg (sub_nonneg.mpr (mono lo)) (show 0≤2*z-c k-c p by linarith [mono lo]),sq_nonneg (c q-z)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr (mono hi)) (show 0≤c q+c k-2*z by linarith [mono hi]),sq_nonneg (c p-z)]
    by_cases h : u≤k
    · exact bound u v h (by dsimp [n] at sum;omega)
    · rw [add_comm];exact bound v u (by dsimp [n] at sum;omega) (by omega)
  have same : (∫ g,F (fun j => !g j) ∂iid fairGate n) = ∫ g,F g ∂iid fairGate n := by
    conv_rhs => rw [← (ORRW.Theorem11.Coupling.flip_gate_law n).map_eq,integral_map (ORRW.Theorem11.Coupling.flip_gate_law n).measurable.aemeasurable
      (measurable_of_countable F).aestronglyMeasurable]
  have mean : (∫ g,F g ∂iid fairGate n) = clockMoment (halfIdleTable T) a ha n z := by
    have mp := gate_word_law (L := L) a ha n
    change _ = ∫ w,cost w ∂_
    rw [← mp.map_eq,integral_map mp.measurable.aemeasurable (measurable_of_countable cost).aestronglyMeasurable,
      integral_prod _ Integrable.of_finite]
  have averaged := integral_mono (μ := iid fairGate n) (integrable_const _) Integrable.of_finite pair
  rw [integral_const,measureReal_univ_eq_one,one_smul,integral_add Integrable.of_finite Integrable.of_finite,same,mean] at averaged
  simpa [two_mul,n] using averaged

#print axioms clockMoment_of_halfIdle
end ORRW.Theorem11.Coupling
