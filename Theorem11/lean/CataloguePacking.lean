import ControllerTriggers
import FreshRetryWindows

open Set Filter
open scoped Classical
namespace ORRW.Theorem11.Coupling.OuterEntrance
open ORRW.ControllerTriggers ProposalArrays PathMaximum
variable {d : ℕ}

/-- Each old radius-r ball contains at most 21^d members of a separated r/10 net. -/
theorem refined_packing (A S : Finset (Cell d)) (r : ℝ) (hr : 0 < r)
    (sep : separated id (r/10) A) (cover : ∀ y ∈ A, ∃ x ∈ S, dist y x < r) :
    A.card ≤ S.card * 21^d := by
  let B := fun x => A.filter (fun y => dist y x < r)
  have sub : A ⊆ S.biUnion B := fun y hy => by
    obtain ⟨x,hx,h⟩ := cover y hy
    exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨hy,h⟩⟩
  have bound (x : Cell d) : (B x).card ≤ 21^d := by
    have est := packing_count (B x) x r (r/10) (by positivity) hr.le
      (fun _ hy _ hz diff => sep (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hz).1 diff)
      (fun _ hy => (Finset.mem_filter.mp hy).2.le)
    rw [show 1+2*r/(r/10) = 21 by field_simp; ring] at est
    exact_mod_cast est
  apply (Finset.card_le_card sub).trans
  apply Finset.card_biUnion_le.trans
  simpa using (Finset.sum_le_sum (s:=S) (fun x _ => bound x))

/-- Encode absolute lattice subsets using H optional slots, including empty lists. -/
noncomputable def slotSet {X : Type*} (U : Finset X) {H : ℕ}
    (s : Fin H → Option U) : Finset X :=
  Finset.univ.image (fun i : Occupied s => (readSlot s i).val)

theorem slotSet_card {X : Type*} (U : Finset X) {H : ℕ} (s : Fin H → Option U) :
    (slotSet U s).card ≤ H := by
  apply Finset.card_image_le.trans
  rw [Finset.card_univ]
  exact (Fintype.card_le_of_injective (fun i : Occupied s => i.val) Subtype.val_injective).trans
    (Fintype.card_fin H).le

theorem encode_subset {X : Type*} (U A : Finset X) {H : ℕ} (sub : A ⊆ U) (size : A.card ≤ H) :
    ∃ s : Fin H → Option U, slotSet U s = A := by
  obtain ⟨s,e,val⟩ := encodeSlots (n:=H) (ι:=↥A) (by simpa using size)
    (fun i => (⟨i.val,sub i.property⟩ : U))
  refine ⟨s,Finset.ext (fun x => ?_)⟩
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [val]
    exact j.property
  · intro hx
    exact Finset.mem_image.mpr ⟨e ⟨x,hx⟩,Finset.mem_univ _,by rw [val]⟩

/-- One extra power absorbs all fixed constants, including the number of annuli. -/
theorem slot_budget (d H tags : ℕ) (C : ℝ) :
    ∀ᶠ R : ℕ in atTop, ∀ n : ℕ, (n:ℝ) ≤ C*(R:ℝ)^(d:ℝ) →
      ((tags * (n+1)^H : ℕ):ℝ) ≤ (R:ℝ)^((d*H+1:ℕ):ℝ) := by
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((tags:ℝ)*(C+1)^H)] with R one large
  intro n bound
  rw [Real.rpow_natCast] at bound ⊢
  have hi : (1:ℝ) ≤ R := by exact_mod_cast one
  have sz : (n:ℝ)+1 ≤ (C+1)*(R:ℝ)^d := by
    rw [add_mul,one_mul]
    exact add_le_add bound (one_le_pow₀ hi)
  push_cast
  calc
    _ ≤ (tags:ℝ)*((C+1)*(R:ℝ)^d)^H := by gcongr
    _ = ((tags:ℝ)*(C+1)^H)*(R:ℝ)^(d*H) := by rw [mul_pow, pow_mul, mul_assoc]
    _ ≤ (R:ℝ)*(R:ℝ)^(d*H) := mul_le_mul_of_nonneg_right large (by positivity)
    _ = _ := by rw [pow_succ,mul_comm]

/-- Each excluded radius can block at most one point on the grid. -/
theorem avoid_radii {X : Type*} (U : Finset X) (f : X → ℝ) (n : ℕ)
    (count : U.card ≤ n) (a step gap : ℝ) (hs : 2*gap < step) (hg : 0 ≤ gap) :
    ∃ i : Fin (n+1), ∀ x ∈ U, gap < |f x - (a + step*i.val)| := by
  by_contra! h
  choose x mem near using h
  have strict (i j : Fin (n+1)) (lt : i < j) : x i ≠ x j := by
    intro eq
    have hi' := (abs_le.mp (near i)).2
    have hj' := (abs_le.mp (near j)).1
    rw [eq] at hi'
    have le : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from lt)
    linarith only [hi',hj',hs,mul_le_mul_of_nonneg_left le (by linarith : 0 ≤ step)]
  have inj : Function.Injective (fun i => (⟨x i,mem i⟩ : U)) := by
    intro i j eq
    have e := congrArg Subtype.val eq
    rcases lt_trichotomy i j with h|h|h
    · exact (strict i j h e).elim
    · exact h
    · exact (strict j i h e.symm).elim
  have sz := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fin,Fintype.card_coe] at sz
  omega

end ORRW.Theorem11.Coupling.OuterEntrance
