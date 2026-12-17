import ExcursionReturnBoundary

open Set
open scoped Classical
namespace ORRW.Theorem11.Coupling
open PathMaximum ORRW.Theorem11.Occupation
namespace OuterEntrance
variable {d : ℕ} {Ω : Type*} (reg : Set (Cell d)) (rad : ℝ)
    (Y : Ω → ℕ → Cell d) (T : Ω → ℕ)

/-- The first padded index exists, even when the terminal tick is zero. -/
theorem real_excursion_iff (w : Ω) (j : ℕ) :
    j < excCount reg rad Y T w ↔ excStart reg rad Y T j w < T w := by
  refine ⟨lt_excCount reg rad Y T,fun live => ?_⟩
  have grows (k : ℕ) : k ≤ excStart reg rad Y T k w := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.succ_le_of_lt (ih.trans_lt (excStart_lt_succ reg rad Y T k w))
  have ne : {k | T w ≤ excStart reg rad Y T k w}.Nonempty := ⟨T w,grows _⟩
  have pad : T w ≤ excStart reg rad Y T (excCount reg rad Y T w) w := Nat.sInf_mem ne
  exact lt_of_not_ge fun h => ((not_le.mpr live) (pad.trans (excStart_mono reg rad Y T h w)))

/-- A reset is charged at the *next* block start, only for a genuine return.
The initial entrance, hole skips within an excursion and padded starts cost zero. -/
def returnsAt (w : Ω) (s : ℕ) : Prop :=
  s < T w ∧ ∃ k : ℕ, s = excStart reg rad Y T (k+1) w

/-- If the previous excursion ended, searching forward from that endpoint
produces exactly the return used for accounting. -/
theorem return_of_first_entry (w : Ω) (k s : ℕ) (live : s < T w)
    (after : excEnd reg rad Y T k w ≤ s) (entry : Y w s ∈ reg)
    (first : ∀ v, excEnd reg rad Y T k w ≤ v → v < s → Y w v ∉ reg) :
    returnsAt reg rad Y T w s := by
  refine ⟨live,k,le_antisymm ?_ ?_⟩
  · by_contra! early
    have prev := excEnd_le_start_succ reg rad Y T k w
    rcases excStart_spec reg rad Y T (k+1) w with h | h
    · exact first _ prev early h.2
    · omega
  · rw [excStart_succ]
    exact firstAfter_le after (Or.inl ⟨live,entry⟩)

/-- Distinct successor starts charged as returns inject into the positive
real excursion indices. No assertion about the unobserved future is needed. -/
theorem returns_card (w : Ω) (start : ℕ → ℕ) (n : ℕ)
    (strict : ∀ j < n, start j < start (j+1)) :
    ((Finset.range n).filter (fun j => returnsAt reg rad Y T w (start (j+1)))).card ≤
      excCount reg rad Y T w - 1 := by
  let cuts := (Finset.range n).filter (fun j => returnsAt reg rad Y T w (start (j+1)))
  let f := fun j => start (j+1)
  let g := fun k => excStart reg rad Y T k w
  have inc (i j : ℕ) (h : i < j) (hj : j ≤ n) : start i < start j := by
    induction j,h using Nat.le_induction with
    | base => exact strict i (by omega)
    | succ j _ ih => exact (ih (by omega)).trans (strict j (by omega))
  have inj : Set.InjOn f (↑cuts : Set ℕ) := by
    intro i hi j hj eq
    have a := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have b := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    rcases lt_trichotomy i j with h|h|h
    · exact ((inc (i+1) (j+1) (by omega) b).ne eq).elim
    · exact h
    · exact ((inc (j+1) (i+1) (by omega) a).ne eq.symm).elim
  have sub : cuts.image f ⊆ (Finset.Ico 1 (excCount reg rad Y T w)).image g := by
    intro s hs
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨live,k,eq⟩ := (Finset.mem_filter.mp hj).2
    rw [eq] at live
    exact Finset.mem_image.mpr ⟨k+1,Finset.mem_Ico.mpr
      ⟨by omega,(real_excursion_iff reg rad Y T w _).mpr live⟩,eq.symm⟩
  calc
    cuts.card = (cuts.image f).card := (Finset.card_image_iff.mpr inj).symm
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ _ := Finset.card_image_le
    _ = _ := Nat.card_Ico _ _

end OuterEntrance
end ORRW.Theorem11.Coupling
