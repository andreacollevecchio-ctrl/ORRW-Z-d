import NearestNeighbourVariance
import JumpCount
import Mathlib.Probability.ProductMeasure

/-!
Task 57: symmetry (`Symm` of `NearestNeighbourVariance.lean`) of the fresh nearest-neighbour ORRW on `ℤ^d`
started at `0` with empty marks, from the actual ORRW dynamics (`tick`, `localTick`, `run` of `Theorem11`).

Route: an explicit measure-preserving relabelling of the proposal rows.

1. *Equivariance* (`tick_equiv`, `run_equiv`, `jumpCount_equiv`).  Let `φ : G →+ G` be injective and
   `π : L → L` a relabelling of proposal labels with `T i (π l) = φ-image of T i l` (`Equivariant`).  Then
   running the relabelled rows `relabel π r` from the transported state `actState φ s` (positions mapped
   by `φ`, the traversed-edge set mapped edge by edge) gives the `actState φ`-image of the original run.
   The marks, acceptance (`e ∈ marks ∨ coin`), the relative recentring `v - d` and the genuine-jump count
   are all preserved; this is where every transition weight and the normalising denominators are
   respected: the walk is the same deterministic function of the rows.
2. *Genuine-jump index* (`genTime`, `genState`): the state at the first tick with `n` genuine jumps;
   the start state if there is none.  `genState_equiv` is the equivariance of the `n`-th genuine-jump state.
3. *The lattice* (`latticeTable`: `I = Unit`, `L = Fin d × Bool`, step `±e_k`): the reflections
   `flipHom i` and coordinate permutations `permHom σ` are equivariant with `flipDir i`, `permDir σ`.
4. *Measure preservation* (`relabelSeq_map`): the infinite product `Measure.infinitePi (fun _ => ν)` of the
   row law is invariant under coordinatewise relabelling when `ν` is (`hν`, true for a uniform label and any
   coin law, `rowLaw_relabel`).
5. *Export* (`fresh_symm`): `Symm P W` with `W n` the genuine-jump position, including measurability of
   `W n` (`measurable_Wpos`) and `|W_n(j)| ≤ n` (`Wpos_bound`).  Then `fresh_mean_zero` and
   `fresh_covariance_scalar` apply `mean_zero` and `moment_eq`.

For the concrete uniform proposal law, `fresh_tickLaw_symm` verifies invariance under flips and
permutations. The covariance defect and its asymptotic rate are separate estimates.
The fresh start matters: an arbitrary marked initial set can break reflection symmetry
(`actState φ s ≠ s` in general).
-/

open MeasureTheory ProbabilityTheory Set Finset
open scoped Classical ENNReal

namespace ORRW.FreshLatticeSymmetry

open ORRW.Theorem11.ProposalArrays ORRW.Theorem11.JumpClock ORRW.NearestNeighbourVariance

/-! ## 1. Equivariance of the generic ORRW dynamics -/

section Equivariance

variable {G I L : Type*} [AddCommGroup G]

/-- An endomorphism of `G` acting on vertices. -/
def actV (φ : G →+ G) (v : G × I) : G × I := (φ v.1, v.2)

/-- The action on traversed-edge sets. -/
noncomputable def actMarks (φ : G →+ G) (m : Marks G I) : Marks G I := m.image (Sym2.map (actV φ))

/-- The action on states: positions by `φ`, marks edge by edge. -/
noncomputable def actState (φ : G →+ G) (s : G × I × Marks G I) : G × I × Marks G I :=
  (φ s.1, s.2.1, actMarks φ s.2.2)

/-- Relabelling of the proposals of a row. -/
def relabel (π : L → L) (r : Rows I L) : Rows I L := fun i => (π (r i).1, (r i).2)

theorem relabel_fst (π : L → L) (r : Rows I L) (i : I) : (relabel π r i).1 = π (r i).1 := rfl

theorem relabel_snd (π : L → L) (r : Rows I L) (i : I) : (relabel π r i).2 = (r i).2 := rfl

/-- The adjacency table intertwines `π` and `φ`. -/
def Equivariant (T : Table G I L) (φ : G →+ G) (π : L → L) : Prop :=
  ∀ i l, T i (π l) = (T i l).map (actV φ)

theorem actV_injective {φ : G →+ G} (hφ : Function.Injective φ) :
    Function.Injective (actV (I := I) φ) := by
  intro v w h
  simp only [actV, Prod.mk.injEq] at h
  exact Prod.ext (hφ h.1) h.2

theorem mem_actMarks {φ : G →+ G} (hφ : Function.Injective φ) (e : Sym2 (G × I)) (m : Marks G I) :
    Sym2.map (actV φ) e ∈ actMarks φ m ↔ e ∈ m := by
  unfold actMarks
  rw [Finset.mem_image]
  constructor
  · rintro ⟨e', he', h⟩
    have h2 : e' = e := Sym2.map.injective (actV_injective hφ) h
    rw [← h2]
    exact he'
  · intro h
    exact ⟨e, h, rfl⟩

theorem actMarks_insert (φ : G →+ G) (e : Sym2 (G × I)) (m : Marks G I) :
    actMarks φ (insert e m) = insert (Sym2.map (actV φ) e) (actMarks φ m) := by
  unfold actMarks
  exact Finset.image_insert _ _ _

theorem actMarks_image (φ : G →+ G) (g g' : G × I → G × I)
    (hcomm : ∀ v, actV φ (g v) = g' (actV φ v)) (m : Marks G I) :
    actMarks φ (m.image (Sym2.map g)) = (actMarks φ m).image (Sym2.map g') := by
  unfold actMarks
  rw [Finset.image_image, Finset.image_image]
  refine Finset.image_congr (fun e _ => ?_)
  simp only [Function.comp_apply, Sym2.map_map]
  congr 1
  funext v
  exact hcomm v

theorem actMarks_empty (φ : G →+ G) : actMarks φ (∅ : Marks G I) = ∅ := by
  unfold actMarks
  exact Finset.image_empty _

theorem localTick_none {T : Table G I L} {r : Rows I L} {i : I} (m : Marks G I)
    (h : T i (r i).1 = none) : localTick T r i m = (0, i, m) := by
  simp [localTick, h]

theorem localTick_pos {T : Table G I L} {r : Rows I L} {i : I} (m : Marks G I) {d : G} {j : I}
    (h : T i (r i).1 = some (d, j)) (hc : s((0, i), (d, j)) ∈ m ∨ (r i).2 = true) :
    localTick T r i m =
      (d, j, (insert s((0, i), (d, j)) m).image (Sym2.map (fun v : G × I => (v.1 - d, v.2)))) := by
  simp [localTick, h, hc]

theorem localTick_neg {T : Table G I L} {r : Rows I L} {i : I} (m : Marks G I) {d : G} {j : I}
    (h : T i (r i).1 = some (d, j)) (hc : ¬ (s((0, i), (d, j)) ∈ m ∨ (r i).2 = true)) :
    localTick T r i m = (0, i, m) := by
  simp [localTick, h, hc]

/-- One local tick commutes with the symmetry. -/
theorem localTick_equiv {T : Table G I L} {φ : G →+ G} {π : L → L} (hφ : Function.Injective φ)
    (hE : Equivariant T φ π) (r : Rows I L) (i : I) (m : Marks G I) :
    localTick T (relabel π r) i (actMarks φ m) =
      (φ (localTick T r i m).1, (localTick T r i m).2.1, actMarks φ (localTick T r i m).2.2) := by
  have hT : T i (π (r i).1) = (T i (r i).1).map (actV φ) := hE i _
  rcases hr : T i (r i).1 with _ | ⟨d, j⟩
  · have hT' : T i (relabel π r i).1 = none := by
      rw [relabel_fst, hT, hr]
      rfl
    rw [localTick_none _ hT', localTick_none _ hr]
    simp
  · have hT' : T i (relabel π r i).1 = some (φ d, j) := by
      rw [relabel_fst, hT, hr]
      rfl
    have he : Sym2.map (actV φ) s((0, i), (d, j)) = s((0, i), (φ d, j)) := by
      simp [Sym2.map_pair_eq, actV]
    have hmem := mem_actMarks (I := I) hφ s((0, i), (d, j)) m
    rw [he] at hmem
    by_cases hc : s((0, i), (d, j)) ∈ m ∨ (r i).2 = true
    · have hc' : s((0, i), (φ d, j)) ∈ actMarks φ m ∨ (relabel π r i).2 = true := by
        rcases hc with h | h
        · exact Or.inl (hmem.2 h)
        · exact Or.inr h
      rw [localTick_pos _ hT' hc', localTick_pos _ hr hc]
      have hcomm : ∀ v : G × I, actV φ ((fun v : G × I => (v.1 - d, v.2)) v) =
          (fun v : G × I => (v.1 - φ d, v.2)) (actV φ v) := by
        intro v
        simp [actV, map_sub]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      show (insert s((0, i), (φ d, j)) (actMarks φ m)).image
          (Sym2.map (fun v : G × I => (v.1 - φ d, v.2))) =
        actMarks φ ((insert s((0, i), (d, j)) m).image (Sym2.map (fun v : G × I => (v.1 - d, v.2))))
      rw [actMarks_image φ _ (fun v : G × I => (v.1 - φ d, v.2)) hcomm, actMarks_insert, he]
    · have hc' : ¬ (s((0, i), (φ d, j)) ∈ actMarks φ m ∨ (relabel π r i).2 = true) := by
        rintro (h | h)
        · exact hc (Or.inl (hmem.1 h))
        · exact hc (Or.inr h)
      rw [localTick_neg _ hT' hc', localTick_neg _ hr hc]
      simp

/-- **The ORRW tick is equivariant**: relabelled rows from the transported state give the transported
next state. -/
theorem tick_equiv {T : Table G I L} {φ : G →+ G} {π : L → L} (hφ : Function.Injective φ)
    (hE : Equivariant T φ π) (r : Rows I L) (s : G × I × Marks G I) :
    tick T (relabel π r) (actState φ s) = actState φ (tick T r s) := by
  have h := localTick_equiv hφ hE r s.2.1 s.2.2
  simp only [tick, actState]
  rw [h]
  simp [map_add]

theorem run_equiv {T : Table G I L} {φ : G →+ G} {π : L → L} (hφ : Function.Injective φ)
    (hE : Equivariant T φ π) (rows : List (Rows I L)) (s : G × I × Marks G I) :
    run T (actState φ s) (rows.map (relabel π)) = actState φ (run T s rows) := by
  induction rows generalizing s with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, run, List.foldl_cons] at ih ⊢
    rw [tick_equiv hφ hE]
    exact ih (tick T r s)

theorem jump_act {φ : G →+ G} (hφ : Function.Injective φ) (x y : G × I) :
    jump (actV φ x) (actV φ y) = jump x y := by
  unfold jump
  by_cases h : x = y
  · simp [h]
  · have h' : actV φ x ≠ actV φ y := fun h2 => h (actV_injective hφ h2)
    simp [h, h']

theorem jumpCount_equiv {T : Table G I L} {φ : G →+ G} {π : L → L} (hφ : Function.Injective φ)
    (hE : Equivariant T φ π) (rows : List (Rows I L)) (s : G × I × Marks G I) :
    jumpCount T (actState φ s) (rows.map (relabel π)) = jumpCount T s rows := by
  induction rows generalizing s with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, jumpCount]
    rw [tick_equiv hφ hE, ih]
    have h1 : vertex (actState φ s) = actV φ (vertex s) := rfl
    have h2 : vertex (actState φ (tick T r s)) = actV φ (vertex (tick T r s)) := rfl
    rw [h1, h2, jump_act hφ]

/-! ## 2. The genuine-jump index -/

/-- The first `t` rows of a row sequence. -/
noncomputable def prefixRows (ω : ℕ → Rows I L) (t : ℕ) : List (Rows I L) := (List.range t).map ω

theorem prefixRows_relabel (π : L → L) (ω : ℕ → Rows I L) (t : ℕ) :
    prefixRows (fun k => relabel π (ω k)) t = (prefixRows ω t).map (relabel π) := by
  unfold prefixRows
  rw [List.map_map]
  rfl

/-- The number of genuine jumps in the first `t` ticks. -/
noncomputable def jcAt (T : Table G I L) (s : State G I) (ω : ℕ → Rows I L) (t : ℕ) : ℕ :=
  jumpCount T s (prefixRows ω t)

/-- The first tick with at least `n` genuine jumps (`0` if there is none). -/
noncomputable def genTime (T : Table G I L) (s : State G I) (ω : ℕ → Rows I L) (n : ℕ) : ℕ :=
  sInf {t | n ≤ jcAt T s ω t}

/-- The state at the `n`-th genuine jump; the initial state if there is no such jump. -/
noncomputable def genState (T : Table G I L) (s : State G I) (ω : ℕ → Rows I L) (n : ℕ) :
    State G I :=
  if ∃ t, n ≤ jcAt T s ω t then run T s (prefixRows ω (genTime T s ω n)) else s

theorem genState_equiv {T : Table G I L} {φ : G →+ G} {π : L → L} (hφ : Function.Injective φ)
    (hE : Equivariant T φ π) (s : State G I) (ω : ℕ → Rows I L) (n : ℕ) :
    genState T (actState φ s) (fun k => relabel π (ω k)) n = actState φ (genState T s ω n) := by
  have hjc : ∀ t, jcAt T (actState φ s) (fun k => relabel π (ω k)) t = jcAt T s ω t := by
    intro t
    unfold jcAt
    rw [prefixRows_relabel, jumpCount_equiv hφ hE]
  have hset : {t | n ≤ jcAt T (actState φ s) (fun k => relabel π (ω k)) t} =
      {t | n ≤ jcAt T s ω t} := by
    ext t
    simp [hjc]
  have htime : genTime T (actState φ s) (fun k => relabel π (ω k)) n = genTime T s ω n := by
    unfold genTime
    rw [hset]
  unfold genState
  by_cases h : ∃ t, n ≤ jcAt T s ω t
  · have h' : ∃ t, n ≤ jcAt T (actState φ s) (fun k => relabel π (ω k)) t := by
      simpa [hjc] using h
    rw [if_pos h', if_pos h, htime, prefixRows_relabel, run_equiv hφ hE]
  · have h' : ¬ ∃ t, n ≤ jcAt T (actState φ s) (fun k => relabel π (ω k)) t := by
      simpa [hjc] using h
    rw [if_neg h', if_neg h]

theorem genTime_spec {T : Table G I L} {s : State G I} {ω : ℕ → Rows I L} {n : ℕ}
    (h : ∃ t, n ≤ jcAt T s ω t) :
    n ≤ jcAt T s ω (genTime T s ω n) ∧ ∀ t < genTime T s ω n, jcAt T s ω t < n := by
  have hne : {t | n ≤ jcAt T s ω t}.Nonempty := h
  refine ⟨Nat.sInf_mem hne, fun t ht => ?_⟩
  have h2 := Nat.not_mem_of_lt_sInf (show t < sInf {t | n ≤ jcAt T s ω t} from ht)
  simpa using h2

theorem jcAt_succ_le (T : Table G I L) (s : State G I) (ω : ℕ → Rows I L) (t : ℕ) :
    jcAt T s ω (t + 1) ≤ jcAt T s ω t + 1 := by
  unfold jcAt prefixRows
  rw [List.range_succ, List.map_append, jumpCount_append]
  have h := jumpCount_le_length T (run T s ((List.range t).map ω)) [ω t]
  simp only [List.length_cons, List.length_nil, zero_add] at h
  simp only [List.map_cons, List.map_nil]
  omega

theorem jcAt_zero (T : Table G I L) (s : State G I) (ω : ℕ → Rows I L) : jcAt T s ω 0 = 0 := by
  simp [jcAt, prefixRows, jumpCount]

theorem jcAt_genTime_le {T : Table G I L} {s : State G I} {ω : ℕ → Rows I L} {n : ℕ}
    (h : ∃ t, n ≤ jcAt T s ω t) : jcAt T s ω (genTime T s ω n) ≤ n := by
  obtain ⟨h1, h2⟩ := genTime_spec h
  rcases Nat.eq_zero_or_pos (genTime T s ω n) with h0 | hpos
  · rw [h0] at h1 ⊢
    have h3 := jcAt_zero T s ω
    omega
  · obtain ⟨u, hu⟩ : ∃ u, genTime T s ω n = u + 1 := ⟨genTime T s ω n - 1, by omega⟩
    have h4 := h2 u (by omega)
    have h3 := jcAt_succ_le T s ω u
    rw [hu]
    omega

end Equivariance

/-! ## 3. The lattice `ℤ^d` -/

section Lattice

variable {d : ℕ}

abbrev Zd (d : ℕ) := Fin d → ℤ

abbrev Dir (d : ℕ) := Fin d × Bool

/-- The nearest-neighbour step `±e_k`. -/
def stepVec (l : Dir d) : Zd d := fun j => if j = l.1 then (if l.2 then 1 else -1) else 0

/-- The adjacency table of `ℤ^d`: one type, labels are the `2d` directions. -/
def latticeTable (d : ℕ) : Table (Zd d) Unit (Dir d) := fun _ l => some (stepVec l, ())

/-- The fresh start: the origin, the unique type, empty marks. -/
def start0 (d : ℕ) : State (Zd d) Unit := (0, (), ∅)

/-- Coordinate reflection as an additive map. -/
def flipHom (i : Fin d) : Zd d →+ Zd d :=
  AddMonoidHom.mk' (fun x => Function.update x i (-x i)) (by
    intro x y
    funext j
    by_cases h : j = i
    · subst h
      simp only [Pi.add_apply, Function.update_self]
      ring
    · simp only [Pi.add_apply, Function.update_of_ne h])

/-- Coordinate permutation as an additive map (`(permHom σ x) j = x (σ j)`). -/
def permHom (σ : Equiv.Perm (Fin d)) : Zd d →+ Zd d :=
  AddMonoidHom.mk' (fun x j => x (σ j)) (fun _ _ => rfl)

theorem flipHom_injective (i : Fin d) : Function.Injective (flipHom i) := by
  intro x y h
  funext j
  have h2 := congrFun h j
  by_cases hj : j = i
  · subst hj
    simpa [flipHom] using h2
  · simpa [flipHom, Function.update_of_ne hj] using h2

theorem permHom_injective (σ : Equiv.Perm (Fin d)) : Function.Injective (permHom σ) := by
  intro x y h
  funext j
  have h2 := congrFun h (σ.symm j)
  simpa [permHom] using h2

/-- The label change implementing the reflection of coordinate `i`. -/
def flipDir (i : Fin d) (l : Dir d) : Dir d := if l.1 = i then (l.1, !l.2) else l

/-- The label change implementing the permutation `σ`. -/
def permDir (σ : Equiv.Perm (Fin d)) (l : Dir d) : Dir d := (σ.symm l.1, l.2)

theorem stepVec_flip (i : Fin d) (l : Dir d) : stepVec (flipDir i l) = flipHom i (stepVec l) := by
  funext j
  simp only [stepVec, flipDir, flipHom, AddMonoidHom.mk'_apply, Function.update_apply]
  split_ifs <;> first | omega | simp_all

theorem stepVec_perm (σ : Equiv.Perm (Fin d)) (l : Dir d) :
    stepVec (permDir σ l) = permHom σ (stepVec l) := by
  funext j
  simp only [stepVec, permDir, permHom, AddMonoidHom.mk'_apply]
  have h : (j = σ.symm l.1) ↔ (σ j = l.1) := (Equiv.apply_eq_iff_eq_symm_apply σ).symm
  simp only [h]

theorem flip_equivariant (i : Fin d) : Equivariant (latticeTable d) (flipHom i) (flipDir i) := by
  intro u l
  exact congrArg (fun x : Zd d => (some (x, ()) : Option (Zd d × Unit))) (stepVec_flip i l)

theorem perm_equivariant (σ : Equiv.Perm (Fin d)) :
    Equivariant (latticeTable d) (permHom σ) (permDir σ) := by
  intro u l
  exact congrArg (fun x : Zd d => (some (x, ()) : Option (Zd d × Unit))) (stepVec_perm σ l)

theorem actState_start_flip (i : Fin d) : actState (flipHom i) (start0 d) = start0 d := by
  unfold actState start0
  refine Prod.ext (map_zero _) (Prod.ext rfl ?_)
  exact actMarks_empty _

theorem actState_start_perm (σ : Equiv.Perm (Fin d)) : actState (permHom σ) (start0 d) = start0 d := by
  unfold actState start0
  refine Prod.ext (map_zero _) (Prod.ext rfl ?_)
  exact actMarks_empty _

/-! ### Genuine-jump position and the bound `|W_n(j)| ≤ n` -/

/-- Positions after `n` genuine jumps, in `ℤ^d` (the origin if fewer than `n` jumps occur). -/
noncomputable def Wpos (d : ℕ) (n : ℕ) (ω : ℕ → Rows Unit (Dir d)) : Zd d :=
  (genState (latticeTable d) (start0 d) ω n).1

/-- The same in lattice coordinates `Fin d → ℝ`. -/
noncomputable def W (d : ℕ) (n : ℕ) (ω : ℕ → Rows Unit (Dir d)) : Fin d → ℝ :=
  fun j => ((Wpos d n ω j : ℤ) : ℝ)

theorem localTick_fst (r : Rows Unit (Dir d)) (i : Unit) (m : Marks (Zd d) Unit) :
    (localTick (latticeTable d) r i m).1 = 0 ∨
      (localTick (latticeTable d) r i m).1 = stepVec (r i).1 := by
  simp only [localTick, latticeTable]
  split_ifs <;> simp

theorem tick_fst (r : Rows Unit (Dir d)) (s : State (Zd d) Unit) :
    (tick (latticeTable d) r s).1 = s.1 ∨
      (tick (latticeTable d) r s).1 = s.1 + stepVec (r s.2.1).1 := by
  have h := localTick_fst r s.2.1 s.2.2
  rcases h with h | h
  · simp only [tick, h, add_zero, eq_self_iff_true, true_or]
  · simp only [tick, h, eq_self_iff_true, or_true]

theorem stepVec_ne_zero (l : Dir d) : stepVec l ≠ 0 := by
  intro h
  have h2 := congrFun h l.1
  cases hb : l.2 <;> simp [stepVec, hb] at h2

theorem abs_stepVec_le (l : Dir d) (j : Fin d) : |stepVec l j| ≤ 1 := by
  simp only [stepVec]
  split_ifs <;> simp

theorem step_disp_le (j : Fin d) (r : Rows Unit (Dir d)) (s : State (Zd d) Unit) :
    |(tick (latticeTable d) r s).1 j - s.1 j| ≤
      (jump (vertex s) (vertex (tick (latticeTable d) r s)) : ℤ) := by
  rcases tick_fst r s with h | h
  · simp [h]
  · have hne : vertex s ≠ vertex (tick (latticeTable d) r s) := by
      intro hv
      have h1 : s.1 = (tick (latticeTable d) r s).1 := congrArg (fun v : Zd d × Unit => v.1) hv
      rw [h] at h1
      have h2 : stepVec (r s.2.1).1 = 0 := by
        have := h1
        simpa using this
      exact stepVec_ne_zero _ h2
    have hj : jump (vertex s) (vertex (tick (latticeTable d) r s)) = 1 := by
      unfold jump
      rw [if_neg hne]
    rw [hj, h]
    simpa using abs_stepVec_le (r s.2.1).1 j

theorem disp_le (j : Fin d) (w : List (Rows Unit (Dir d))) : ∀ s : State (Zd d) Unit,
    |(run (latticeTable d) s w).1 j - s.1 j| ≤ (jumpCount (latticeTable d) s w : ℤ) := by
  induction w with
  | nil =>
    intro s
    simp [run, jumpCount]
  | cons r w ih =>
    intro s
    have h1 := ih (tick (latticeTable d) r s)
    have h2 := step_disp_le j r s
    have h3 := abs_sub_le ((run (latticeTable d) (tick (latticeTable d) r s) w).1 j)
      ((tick (latticeTable d) r s).1 j) (s.1 j)
    have e1 : run (latticeTable d) s (r :: w) = run (latticeTable d) (tick (latticeTable d) r s) w :=
      rfl
    have e2 : jumpCount (latticeTable d) s (r :: w) =
        jump (vertex s) (vertex (tick (latticeTable d) r s)) +
          jumpCount (latticeTable d) (tick (latticeTable d) r s) w := rfl
    rw [e1, e2]
    push_cast
    linarith

/-- `|W_n(j)| ≤ n`: each genuine jump is a nearest-neighbour step. -/
theorem Wpos_bound (n : ℕ) (ω : ℕ → Rows Unit (Dir d)) (j : Fin d) : |Wpos d n ω j| ≤ n := by
  unfold Wpos genState
  by_cases h : ∃ t, n ≤ jcAt (latticeTable d) (start0 d) ω t
  · rw [if_pos h]
    have h1 := disp_le j (prefixRows ω (genTime (latticeTable d) (start0 d) ω n)) (start0 d)
    have h2 := jcAt_genTime_le h
    have h3 : (start0 d).1 j = 0 := rfl
    rw [h3, sub_zero] at h1
    have h4 : jcAt (latticeTable d) (start0 d) ω (genTime (latticeTable d) (start0 d) ω n) ≤ n := h2
    unfold jcAt at h4
    have h5 : (jumpCount (latticeTable d) (start0 d)
        (prefixRows ω (genTime (latticeTable d) (start0 d) ω n)) : ℤ) ≤ n := by exact_mod_cast h4
    exact h1.trans h5
  · rw [if_neg h]
    simp [start0]

theorem W_bound (n : ℕ) (ω : ℕ → Rows Unit (Dir d)) (j : Fin d) : |W d n ω j| ≤ n := by
  unfold W
  have h := Wpos_bound n ω j
  have h2 : (|Wpos d n ω j| : ℤ) ≤ n := h
  have h3 : ((|Wpos d n ω j| : ℤ) : ℝ) ≤ n := by exact_mod_cast h2
  simpa [Int.cast_abs] using h3

/-! ### Measurability -/

theorem ms_exists {Ω : Type*} [MeasurableSpace Ω] {Q : ℕ → Ω → Prop}
    (h : ∀ t, MeasurableSet {ω | Q t ω}) : MeasurableSet {ω | ∃ t, Q t ω} := by
  have e : {ω | ∃ t, Q t ω} = ⋃ t, {ω | Q t ω} := by
    ext ω
    simp
  rw [e]
  exact MeasurableSet.iUnion h

theorem ms_forall {Ω : Type*} [MeasurableSpace Ω] {Q : ℕ → Ω → Prop}
    (h : ∀ t, MeasurableSet {ω | Q t ω}) : MeasurableSet {ω | ∀ t, Q t ω} := by
  have e : {ω | ∀ t, Q t ω} = ⋂ t, {ω | Q t ω} := by
    ext ω
    simp
  rw [e]
  exact MeasurableSet.iInter h

/-- The first `t` rows as a finite tuple. -/
def restr (t : ℕ) (ω : ℕ → Rows Unit (Dir d)) : Fin t → Rows Unit (Dir d) := fun i => ω i

theorem measurable_restr (t : ℕ) : Measurable (restr (d := d) t) :=
  measurable_pi_iff.2 fun i => measurable_pi_apply (i : ℕ)

theorem prefixRows_eq (t : ℕ) (ω : ℕ → Rows Unit (Dir d)) :
    prefixRows ω t = List.ofFn (restr t ω) := by
  apply List.ext_getElem
  · simp [prefixRows, restr]
  · intro i h1 h2
    simp [prefixRows, restr]

theorem measurable_jcAt (t : ℕ) :
    Measurable (fun ω : ℕ → Rows Unit (Dir d) => jcAt (latticeTable d) (start0 d) ω t) := by
  have e : (fun ω : ℕ → Rows Unit (Dir d) => jcAt (latticeTable d) (start0 d) ω t) =
      (fun u : Fin t → Rows Unit (Dir d) =>
        jumpCount (latticeTable d) (start0 d) (List.ofFn u)) ∘ restr t := by
    funext ω
    simp [jcAt, prefixRows_eq]
  rw [e]
  exact (measurable_of_countable _).comp (measurable_restr t)

theorem measurable_posAt (t : ℕ) :
    Measurable (fun ω : ℕ → Rows Unit (Dir d) =>
      (run (latticeTable d) (start0 d) (prefixRows ω t)).1) := by
  have e : (fun ω : ℕ → Rows Unit (Dir d) =>
      (run (latticeTable d) (start0 d) (prefixRows ω t)).1) =
      (fun u : Fin t → Rows Unit (Dir d) =>
        (run (latticeTable d) (start0 d) (List.ofFn u)).1) ∘ restr t := by
    funext ω
    simp [prefixRows_eq]
  rw [e]
  exact (measurable_of_countable _).comp (measurable_restr t)

theorem Wpos_eq_iff (n : ℕ) (ω : ℕ → Rows Unit (Dir d)) (x : Zd d) :
    Wpos d n ω = x ↔
      (∃ t, n ≤ jcAt (latticeTable d) (start0 d) ω t ∧
        (∀ t', t' < t → jcAt (latticeTable d) (start0 d) ω t' < n) ∧
        (run (latticeTable d) (start0 d) (prefixRows ω t)).1 = x) ∨
      ((∀ t, jcAt (latticeTable d) (start0 d) ω t < n) ∧ x = 0) := by
  unfold Wpos genState
  by_cases h : ∃ t, n ≤ jcAt (latticeTable d) (start0 d) ω t
  · rw [if_pos h]
    obtain ⟨h1, h2⟩ := genTime_spec h
    constructor
    · intro hx
      exact Or.inl ⟨_, h1, h2, hx⟩
    · rintro (⟨t, ht1, ht2, ht3⟩ | ⟨hno, _⟩)
      · have hle : genTime (latticeTable d) (start0 d) ω n ≤ t := Nat.sInf_le ht1
        have hge : ¬ genTime (latticeTable d) (start0 d) ω n < t := by
          intro hlt
          exact (Nat.not_lt_of_ge h1) (ht2 _ hlt)
        have heq : genTime (latticeTable d) (start0 d) ω n = t := by omega
        rw [heq]
        exact ht3
      · obtain ⟨t, ht⟩ := h
        exact absurd ht (by have := hno t; omega)
  · rw [if_neg h]
    have hno : ∀ t, jcAt (latticeTable d) (start0 d) ω t < n := by
      intro t
      exact lt_of_not_ge (fun ht => h ⟨t, ht⟩)
    constructor
    · intro hx
      exact Or.inr ⟨hno, hx.symm⟩
    · rintro (⟨t, ht1, _, _⟩ | ⟨_, hx⟩)
      · exact absurd ht1 (by have := hno t; omega)
      · exact hx.symm

theorem measurable_Wpos (n : ℕ) : Measurable (Wpos d n) := by
  refine measurable_to_countable' (fun x => ?_)
  have e : Wpos d n ⁻¹' {x} = {ω | (∃ t, n ≤ jcAt (latticeTable d) (start0 d) ω t ∧
        (∀ t', t' < t → jcAt (latticeTable d) (start0 d) ω t' < n) ∧
        (run (latticeTable d) (start0 d) (prefixRows ω t)).1 = x) ∨
      ((∀ t, jcAt (latticeTable d) (start0 d) ω t < n) ∧ x = 0)} := by
    ext ω
    exact Wpos_eq_iff n ω x
  rw [e]
  have hA : MeasurableSet {ω : ℕ → Rows Unit (Dir d) | ∃ t, n ≤ jcAt (latticeTable d) (start0 d) ω t ∧
        (∀ t', t' < t → jcAt (latticeTable d) (start0 d) ω t' < n) ∧
        (run (latticeTable d) (start0 d) (prefixRows ω t)).1 = x} := by
    refine ms_exists (fun t => ?_)
    have h1 : MeasurableSet {ω : ℕ → Rows Unit (Dir d) |
        n ≤ jcAt (latticeTable d) (start0 d) ω t} :=
      measurableSet_le measurable_const (measurable_jcAt t)
    have h2 : MeasurableSet {ω : ℕ → Rows Unit (Dir d) |
        ∀ t', t' < t → jcAt (latticeTable d) (start0 d) ω t' < n} := by
      refine ms_forall (fun t' => ?_)
      by_cases hlt : t' < t
      · simp only [hlt, true_implies]
        exact measurableSet_lt (measurable_jcAt t') measurable_const
      · simp only [hlt, false_implies, Set.setOf_true]
        exact MeasurableSet.univ
    have h3 : MeasurableSet {ω : ℕ → Rows Unit (Dir d) |
        (run (latticeTable d) (start0 d) (prefixRows ω t)).1 = x} :=
      (measurable_posAt t) (measurableSet_singleton x)
    exact h1.inter (h2.inter h3)
  have hB : MeasurableSet {ω : ℕ → Rows Unit (Dir d) |
      (∀ t, jcAt (latticeTable d) (start0 d) ω t < n) ∧ x = 0} := by
    by_cases hx : x = 0
    · simp only [hx, and_true]
      exact ms_forall (fun t => measurableSet_lt (measurable_jcAt t) measurable_const)
    · simp only [hx, and_false, Set.setOf_false]
      exact MeasurableSet.empty
  exact hA.union hB

theorem measurable_W (n : ℕ) : Measurable (W d n) := by
  have h : Measurable (fun x : Zd d => fun j : Fin d => ((x j : ℤ) : ℝ)) :=
    measurable_of_countable _
  exact h.comp (measurable_Wpos n)

end Lattice

/-! ## 4. Measure preservation of the relabelling of the row sequence -/

section Product

variable {I L : Type*} [MeasurableSpace L]

theorem measurable_relabelSeq {π : L → L} (hπ : Measurable (relabel (I := I) π)) :
    Measurable (fun (ω : ℕ → Rows I L) (k : ℕ) => relabel π (ω k)) :=
  measurable_pi_iff.2 fun k => hπ.comp (measurable_pi_apply k)

/-- The infinite product of a relabelling-invariant row law is relabelling-invariant. -/
theorem relabelSeq_map (ν : Measure (Rows I L)) [IsProbabilityMeasure ν] {π : L → L}
    (hπ : Measurable (relabel (I := I) π)) (hν : ν.map (relabel π) = ν) :
    (Measure.infinitePi (fun _ : ℕ => ν)).map (fun (ω : ℕ → Rows I L) (k : ℕ) => relabel π (ω k)) =
      Measure.infinitePi (fun _ : ℕ => ν) := by
  refine Measure.eq_infinitePi (fun _ : ℕ => ν) (fun s t ht => ?_)
  rw [Measure.map_apply (measurable_relabelSeq hπ) (MeasurableSet.pi s.countable_toSet ht)]
  have e : (fun (ω : ℕ → Rows I L) (k : ℕ) => relabel π (ω k)) ⁻¹' Set.pi (↑s) t =
      Set.pi (↑s) (fun k => relabel π ⁻¹' t k) := by
    ext ω
    simp [Set.mem_pi]
  rw [e, Measure.infinitePi_pi _ (fun i hi => hπ (ht i hi))]
  refine Finset.prod_congr rfl (fun i hi => ?_)
  rw [← Measure.map_apply hπ (ht i hi), hν]

end Product

/-! ## 5. The row law and the export -/

section Export

variable {d : ℕ}

/-- The ORRW row law at the unique type: a label from `ℓ` and an independent coin from `c`. -/
noncomputable def rowLaw (ℓ : Measure (Dir d)) (c : Measure Bool) : Measure (Rows Unit (Dir d)) :=
  (ℓ.prod c).map (fun p : Dir d × Bool => fun _ : Unit => p)

instance rowLaw_probability (ℓ : Measure (Dir d)) (c : Measure Bool) [IsProbabilityMeasure ℓ]
    [IsProbabilityMeasure c] : IsProbabilityMeasure (rowLaw ℓ c) := by
    unfold rowLaw
    exact isProbabilityMeasure_map
      ((measurable_pi_iff.2 fun _ => measurable_id : Measurable
        (fun p : Dir d × Bool => fun _ : Unit => p)).aemeasurable)

theorem measurable_relabel_lattice {π : Dir d → Dir d} :
    Measurable (relabel (I := Unit) π) :=
  measurable_of_countable _

theorem rowLaw_relabel (ℓ : Measure (Dir d)) (c : Measure Bool) [IsProbabilityMeasure ℓ]
    [IsProbabilityMeasure c] {π : Dir d → Dir d} (hℓ : ℓ.map π = ℓ) :
    (rowLaw ℓ c).map (relabel π) = rowLaw ℓ c := by
  have hπ : Measurable π := measurable_of_countable _
  have hemb : Measurable (fun p : Dir d × Bool => fun _ : Unit => p) :=
    measurable_pi_iff.2 fun _ => measurable_id
  unfold rowLaw
  rw [Measure.map_map measurable_relabel_lattice hemb]
  have e : (relabel (I := Unit) π ∘ fun p : Dir d × Bool => fun _ : Unit => p) =
      (fun p : Dir d × Bool => fun _ : Unit => p) ∘ Prod.map π id := by
    funext p
    rfl
  rw [e, ← Measure.map_map hemb (hπ.prodMap measurable_id),
    ← Measure.map_prod_map ℓ c hπ measurable_id, hℓ, Measure.map_id]

/-- The row process: i.i.d. rows with law `ν`. -/
noncomputable def rowProc (ν : Measure (Rows Unit (Dir d))) [IsProbabilityMeasure ν] : Measure (ℕ → Rows Unit (Dir d)) :=
  Measure.infinitePi (fun _ : ℕ => ν)

theorem W_flip (i : Fin d) (n : ℕ) (ω : ℕ → Rows Unit (Dir d)) :
    flipCoord i (W d n ω) = W d n (fun k => relabel (flipDir i) (ω k)) := by
  have h : Wpos d n (fun k => relabel (flipDir i) (ω k)) = flipHom i (Wpos d n ω) := by
    unfold Wpos
    have := genState_equiv (flipHom_injective i) (flip_equivariant i) (start0 d) ω n
    rw [actState_start_flip] at this
    rw [this]
    rfl
  funext j
  unfold W
  rw [h]
  by_cases hj : j = i
  · subst hj
    simp [flipCoord, flipHom]
  · simp [flipCoord, flipHom, Function.update_of_ne hj]

theorem W_perm (σ : Equiv.Perm (Fin d)) (n : ℕ) (ω : ℕ → Rows Unit (Dir d)) :
    permCoord σ (W d n ω) = W d n (fun k => relabel (permDir σ) (ω k)) := by
  have h : Wpos d n (fun k => relabel (permDir σ) (ω k)) = permHom σ (Wpos d n ω) := by
    unfold Wpos
    have := genState_equiv (permHom_injective σ) (perm_equivariant σ) (start0 d) ω n
    rw [actState_start_perm] at this
    rw [this]
    rfl
  funext j
  unfold W
  rw [h]
  rfl

/-- **`Symm` for the fresh nearest-neighbour ORRW.**  `ν` is the law of one row of proposals, invariant
under the relabellings induced by coordinate reflections and permutations. -/
theorem fresh_symm (ν : Measure (Rows Unit (Dir d))) [IsProbabilityMeasure ν]
    (hflip : ∀ i : Fin d, ν.map (relabel (flipDir i)) = ν)
    (hperm : ∀ σ : Equiv.Perm (Fin d), ν.map (relabel (permDir σ)) = ν) :
    Symm (rowProc ν) (W d) := by
  refine ⟨measurable_W, W_bound, ?_, ?_⟩
  · intro n i
    have e : (fun ω => flipCoord i (W d n ω)) =
        (W d n) ∘ (fun (ω : ℕ → Rows Unit (Dir d)) (k : ℕ) => relabel (flipDir i) (ω k)) := by
      funext ω
      exact W_flip i n ω
    rw [e, ← Measure.map_map (measurable_W n)
      (measurable_relabelSeq (measurable_relabel_lattice (π := flipDir i)))]
    unfold rowProc
    rw [relabelSeq_map ν (measurable_relabel_lattice (π := flipDir i)) (hflip i)]
  · intro n σ
    have e : (fun ω => permCoord σ (W d n ω)) =
        (W d n) ∘ (fun (ω : ℕ → Rows Unit (Dir d)) (k : ℕ) => relabel (permDir σ) (ω k)) := by
      funext ω
      exact W_perm σ n ω
    rw [e, ← Measure.map_map (measurable_W n)
      (measurable_relabelSeq (measurable_relabel_lattice (π := permDir σ)))]
    unfold rowProc
    rw [relabelSeq_map ν (measurable_relabel_lattice (π := permDir σ)) (hperm σ)]

/-- Zero mean of the genuine-jump position. -/
theorem fresh_mean_zero (ν : Measure (Rows Unit (Dir d))) [IsProbabilityMeasure ν]
    (hflip : ∀ i : Fin d, ν.map (relabel (flipDir i)) = ν)
    (hperm : ∀ σ : Equiv.Perm (Fin d), ν.map (relabel (permDir σ)) = ν) (n : ℕ) (j : Fin d) :
    ∫ ω, W d n ω j ∂(rowProc ν) = 0 :=
  mean_zero (fresh_symm ν hflip hperm) n j

/-- **Scalar covariance at each `n`**: `Cov(W_n) = v_n I`. -/
theorem fresh_covariance_scalar (ν : Measure (Rows Unit (Dir d))) [IsProbabilityMeasure ν]
    (hflip : ∀ i : Fin d, ν.map (relabel (flipDir i)) = ν)
    (hperm : ∀ σ : Equiv.Perm (Fin d), ν.map (relabel (permDir σ)) = ν) (n : ℕ) (i0 j k : Fin d) :
    moment (rowProc ν) (W d) n j k = if j = k then moment (rowProc ν) (W d) n i0 i0 else 0 :=
  moment_eq (fresh_symm ν hflip hperm) n i0 j k

/-- The invariance hypotheses for the product row law, from invariance of the label law `ℓ`
(true for the uniform law on the `2d` directions) and an arbitrary coin law. -/
theorem rowLaw_symm (ℓ : Measure (Dir d)) (c : Measure Bool) [IsProbabilityMeasure ℓ]
    [IsProbabilityMeasure c] (hℓflip : ∀ i : Fin d, ℓ.map (flipDir i) = ℓ)
    (hℓperm : ∀ σ : Equiv.Perm (Fin d), ℓ.map (permDir σ) = ℓ) :
    Symm (rowProc (rowLaw ℓ c)) (W d) := by
  exact fresh_symm (rowLaw ℓ c) (fun i => rowLaw_relabel ℓ c (hℓflip i))
    (fun σ => rowLaw_relabel ℓ c (hℓperm σ))

private theorem uniform_map_perm {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : Equiv.Perm α) :
    (PMF.uniformOfFintype α).toMeasure.map p = (PMF.uniformOfFintype α).toMeasure := by
  classical
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have pre : p ⁻¹' {x} = {p.symm x} := by
    ext y
    exact p.apply_eq_iff_eq_symm_apply
  rw [pre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp [PMF.uniformOfFintype_apply]

/-- For the actual proposal law the direction symmetries follow from uniformity. -/
theorem fresh_tickLaw_symm [NeZero d] (a : ℝ≥0∞) (ha : a ≤ 1) :
    Symm (rowProc (tickLaw Unit (Dir d) a ha)) (W d) := by
  let ℓ := (PMF.uniformOfFintype (Dir d)).toMeasure
  let c := (PMF.bernoulli a ha).toMeasure
  have erow : rowLaw ℓ c = tickLaw Unit (Dir d) a ha :=
    (MeasurePreserving.symm _ (measurePreserving_funUnique (ℓ.prod c) Unit)).map_eq
  apply fresh_symm
  · intro i
    rw [← erow]
    apply rowLaw_relabel
    let f : Equiv.Perm (Dir d) :=
      { toFun := flipDir i, invFun := flipDir i
        left_inv := by rintro ⟨j, b⟩; by_cases h : j = i <;> simp [flipDir, h]
        right_inv := by rintro ⟨j, b⟩; by_cases h : j = i <;> simp [flipDir, h] }
    exact uniform_map_perm f
  · intro σ
    rw [← erow]
    apply rowLaw_relabel
    exact uniform_map_perm (σ.symm.prodCongr (Equiv.refl Bool))

end Export

#print axioms tick_equiv
#print axioms run_equiv
#print axioms jumpCount_equiv
#print axioms genState_equiv
#print axioms Wpos_bound
#print axioms measurable_Wpos
#print axioms relabelSeq_map
#print axioms fresh_symm
#print axioms fresh_mean_zero
#print axioms fresh_covariance_scalar
#print axioms rowLaw_symm
#print axioms fresh_tickLaw_symm

end ORRW.FreshLatticeSymmetry
