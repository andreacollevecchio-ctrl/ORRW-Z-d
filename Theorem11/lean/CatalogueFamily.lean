import CatalogueMesh
import SelectedCatalogue
import SelectedPromotionScales
import OuterUniformRing

open Set Filter
open scoped Classical
namespace ORRW.Theorem11.Coupling.OuterEntrance
open ProposalArrays PathMaximum ORRW.ControllerTriggers ORRW.ChildRestriction
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
variable {d : ℕ}

/-- Uniform parameters of the induction. The grid and the size exponent can be fixed
before the occupation constants and the relaxation budget. -/
structure Family (d : ℕ) where
  g : Mesh d
  e : Cell d ≃L[ℝ] Cell d
  Cv : ℝ
  Lh : ℝ
  D : ℝ
  Clog : ℝ
  K : ℝ
  cv : 0 ≤ Cv
  l : 1 ≤ Lh
  smooth : 0 < D
  clog : 0 ≤ Clog
  budget : 3*(1+D^2/(1/100:ℝ)^2)*Clog+3 < K

namespace Family
variable (f : Family d)
def lattice : Set (Cell d) := {y | ∃ z : Fin d → ℤ, f.e.symm y = latticePoint z}
noncomputable def tests (j : ℕ) (y : Cell d) :=
  policyWindowTests j y f.Cv f.K f.g.k₁ f.lattice
noncomputable def bandCost : ℝ := f.g.balls * (f.Cv+1)
noncomputable def exponent : ℝ := ((d*f.g.holes+1:ℕ):ℝ)
noncomputable def frame (R : ℕ) (a : f.g.Tag) : FineData d :=
  ⟨⟨f.g.theta a, f.g.ξ, f.Lh, f.D, f.Clog, rScale d R, R⟩, ∅, R/f.g.Q, f.g.δ,
    f.bandCost, f.Cv, f.K, f.g.k₁, f.lattice⟩

def Enumerates (R : ℕ) (c : Cell d) (U : Finset (Cell d)) : Prop :=
  ∀ y, y ∈ U ↔ dist y c ≤ 2*R ∧ y ∈ f.lattice

noncomputable def candidate (R : ℕ) (c : Cell d) (a : f.g.Tag) (S : Finset (Cell d)) :
    FineData d :=
  {f.frame R a with centres := (S.filter ((f.frame R a).tracked c)).image (fun x => x-c)}

noncomputable def catalogue (R : ℕ) (c : Cell d) (U : Finset (Cell d)) :=
  (Finset.univ : Finset (f.g.Tag × (Fin f.g.holes → Option U))).image
    (fun z => f.candidate R c z.1 (slotSet U z.2))

theorem mem_catalogue (R : ℕ) (c : Cell d) (U : Finset (Cell d)) (a : f.g.Tag)
    (S : Finset (Cell d)) (sub : S ⊆ U) (sz : S.card ≤ f.g.holes) :
    f.candidate R c a S ∈ f.catalogue R c U := by
  obtain ⟨s,hs⟩ := encode_subset U S sub sz
  exact Finset.mem_image.mpr ⟨(a,s),Finset.mem_univ _,by simp only [hs]⟩

theorem polynomial :
    ∀ᶠ R : ℕ in atTop, ∀ c U, f.Enumerates R c U →
      ((f.catalogue R c U).card:ℝ) ≤ (R:ℝ)^f.exponent := by
  obtain ⟨C,_,pack⟩ := controller_tracked_centres f.e
  filter_upwards [eventually_ge_atTop 1, slot_budget d f.g.holes (Fintype.card f.g.Tag) C]
    with R hR bound
  intro c U enum
  obtain ⟨V,mem,sz⟩ := pack c R hR
  have eq : U = V := Finset.ext (fun y => (enum y).trans (mem y).symm)
  subst V
  refine le_trans ?_ (bound U.card sz)
  have card := Finset.card_image_le (f:=fun z : f.g.Tag × (Fin f.g.holes → Option U) =>
    f.candidate R c z.1 (slotSet U z.2)) (s:=Finset.univ)
  rw [Finset.card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_option,
    Fintype.card_coe,Fintype.card_fin] at card
  exact_mod_cast card

theorem coarse_scale (R : ℕ) (hR : f.g.Q ≤ R) :
    (R:ℝ) ≤ (2*(f.g.Q:ℝ))*(R/f.g.Q:ℕ) := by
  have qp : 0 < f.g.Q := by have := f.g.q; omega
  have one : 1 ≤ R/f.g.Q := (Nat.le_div_iff_mul_le qp).2 (by simpa)
  have le : f.g.Q ≤ f.g.Q*(R/f.g.Q) := by simpa using Nat.mul_le_mul_left f.g.Q one
  have eq := Nat.mod_add_div R f.g.Q
  have lt := Nat.mod_lt R qp
  exact_mod_cast (show R ≤ 2*f.g.Q*(R/f.g.Q) by rw [mul_assoc]; omega)

theorem member {R : ℕ} {c : Cell d} {U : Finset (Cell d)} {F : FineData d}
    (h : F ∈ f.catalogue R c U) :
    ∃ a : f.g.Tag, ∃ S : Finset (Cell d), S.card ≤ f.g.holes ∧ F = f.candidate R c a S := by
  obtain ⟨⟨a,s⟩,_,rfl⟩ := Finset.mem_image.mp h
  exact ⟨a,_,slotSet_card U s,rfl⟩

theorem centre_card (R : ℕ) (c : Cell d) (a : f.g.Tag) (S : Finset (Cell d))
    (size : S.card ≤ f.g.holes) : (f.candidate R c a S).centres.card ≤ f.g.holes :=
  Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans size)

theorem ring {R : ℕ} (hR : f.g.Q ≤ R) {c : Cell d} {U : Finset (Cell d)}
    {F : FineData d} (h : F ∈ f.catalogue R c U) :
    RingRange F f.g.holes (2*f.g.Q) f.K f.Lh f.D f.bandCost f.Clog f.g.ξ := by
  obtain ⟨a,S,size,rfl⟩ := f.member h
  have kp : 0 ≤ f.K := by
    have b := f.budget
    have := f.clog
    exact (by positivity : 0 ≤ 3*(1+f.D^2/(1/100:ℝ)^2)*f.Clog+3).trans b.le
  have bp : 0 ≤ f.bandCost := by have := f.cv; unfold bandCost; positivity
  refine ⟨rfl,Nat.div_le_self ..,f.coarse_scale R hR,?_,?_,le_rfl,?_,?_,
    ⟨kp,le_rfl⟩,⟨zero_le_one.trans f.l,le_rfl⟩,⟨f.smooth,le_rfl⟩,⟨bp,le_rfl⟩,⟨f.clog,le_rfl⟩⟩
  · exact_mod_cast f.centre_card R c a S size
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    exact (Finset.mem_filter.mp hx).2.2
  · change f.g.ξ ≤ 4*f.g.δ
    linarith [f.g.xi_le,f.g.delta_pos]
  · change f.g.theta a+f.g.ξ ≤ 3
    linarith [(f.g.range a).2,f.g.xi_le,f.g.delta_le]

set_option maxHeartbeats 800000 in
theorem fits (hd : 2 ≤ d) (J : ℝ) (hj : 0 ≤ J) :
    ∀ᶠ R : ℕ in atTop, ∀ c U,
      CatalogueFit (R:=R) (c:=c) (C:=f.tests R c) (f.catalogue R c U) f.e f.g.holes J f.g.k₁ := by
  filter_upwards [promotionFit_eventually hd f.e f.g.holes J f.Lh hj] with R fit
  intro c U
  constructor
  · intro F h
    obtain ⟨a,S,_,rfl⟩ := f.member h
    refine fit (f.candidate R c a S) rfl rfl (f.g.range a).1 ?_ ?_ f.l le_rfl f.clog f.budget
    · change f.g.ξ < 0.1
      linarith [f.g.xi_le,f.g.delta_le]
    · change 1.01 ≤ f.g.theta a-2*f.g.ξ
      linarith [(f.g.range a).1,f.g.xi_le,f.g.delta_le]
  · intro F h; obtain ⟨_,_,_,rfl⟩ := f.member h; rfl
  · intro F h; obtain ⟨_,_,_,rfl⟩ := f.member h; exact fun _ hx => hx
  · intro F h; obtain ⟨_,_,_,rfl⟩ := f.member h; rfl
  · intro F h; obtain ⟨a,S,sz,rfl⟩ := f.member h; exact f.centre_card R c a S sz
  · intro F h; obtain ⟨_,_,_,rfl⟩ := f.member h; exact le_rfl

theorem tests_eq {R : ℕ} {c : Cell d} {U : Finset (Cell d)} {F : FineData d}
    (h : F ∈ f.catalogue R c U) : ∀ j x, F.test j x = f.tests j x := by
  obtain ⟨_,_,_,rfl⟩ := f.member h
  exact fun _ _ => rfl

end Family
end ORRW.Theorem11.Coupling.OuterEntrance
