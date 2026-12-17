import CatalogueScales
import CatalogueWindows

open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling.OuterEntrance
open ProposalArrays PathMaximum TypeSynchronization ORRW.ControllerTriggers ORRW.ChildRestriction ORRW.PolicyRecord
open ORRW.ControllerWindowPredicates ORRW.ParentWindowTiling ORRW.Theorem11.Occupation
variable {d : ℕ} {I L : Type*} {T : Table (Cell d) I L} {i : I} {R N : ℕ}
    {c : Cell d} {C : Conc (Cell d)}
local notation "Word" => Fin (N+1+(hScale (R:ℝ)+1)) → Rows I L
namespace Family
variable (f : Family d) (P : CoverPolicy T i R N c C)

local notation "State" => St (Cell d) I

/-- The whole restricted child record controls all earlier window starts. -/
def CoarsePass (s : ℕ) (w : Word) (x : Cell d) (E : Finset (Cell d)) : Prop :=
  let V := f.tests s x
  let full := through P w (endpoint P w)
  let recd := childTrace (Metric.closedBall x (4*(s:ℝ))) full
  (full.filter (fun z => z.1 ∈ Metric.ball x s)).length ≤ V.M ∧
    ¬ ordFail V recd ∧ E.card ≤ f.g.k₁ ∧
    ∀ j, FailStart V recd j → Covered V recd E j

/-- Fixed mesh selection. The medium band avoids all coarse flags, the narrow
one also avoids every fast exception on a common finite net. -/
theorem annulus_net {J : ℝ} (sc : f.Scales R J) (U : Finset (Cell d)) (enum : f.Enumerates R c U)
    (w : Word) (no : ¬ f.CoarseHit P w) :
    let s := R/f.g.Q
    ∃ (a : f.g.Tag) (V : Finset (Cell d)) (E : Cell d → Finset (Cell d)),
      V.card ≤ f.g.balls ∧ (∀ x ∈ V, f.CoarsePass P s w x (E x)) ∧
      (∀ y ∈ f.lattice, (f.frame R a).band c (4*f.g.δ) y →
        dist y c ≤ 2*R ∧ ∃ x ∈ V, dist y x < s) ∧
      (∀ y, (f.frame R a).band c (5*f.g.ξ) y →
        ∀ x ∈ V, ∀ z ∈ E x, y ∉ Metric.ball z ((rScale d s:ℝ)^d)) := by
  intro s
  have sp : (0:ℝ) < s := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) sc.sp
  have rp : (0:ℝ) < R := sp.trans_le (by exact_mod_cast Nat.div_le_self R f.g.Q)
  have ds : (s:ℝ) ≤ f.g.δ*R := sc.coarse
  have dr := mul_le_mul_of_nonneg_right f.g.delta_le rp.le
  let B := U.filter (fun x => dist x c ≤ 1.4*R ∧ f.Flag P s w x)
  obtain ⟨S,sub,sep,cov⟩ := exists_separated_net id sp B
  have size : S.card ≤ f.g.k₀ := by
    by_contra! h
    apply no
    refine ⟨S,h.le,?_,sep⟩
    intro x hx
    obtain ⟨hu,ht⟩ := Finset.mem_filter.mp (sub hx)
    exact ⟨((enum x).mp hu).2,ht⟩
  obtain ⟨i₀,far⟩ := f.g.coarse_grid c R rp S size
  obtain ⟨A,ua,apart,net⟩ := exists_separated_net id (show 0 < (s:ℝ)/2 by positivity) U
  let V := A.filter (fun x => ¬ f.Flag P s w x)
  have small : V.card ≤ f.g.balls := (Finset.card_filter_le ..).trans
    (f.net_size R sc.large sp c A (fun x hx => ((enum x).mp (ua hx)).1) apart)
  have good (x) (hx : x ∈ V) : ∃ E, f.CoarsePass P s w x E := by
    have nf := (Finset.mem_filter.mp hx).2
    obtain ⟨count,ord,E,sz,ok⟩ := coarse_record (s:=s) x (f.tests s x) rfl rfl
      (through P w (endpoint P w)) nf
    exact ⟨E,count,ord,sz,ok⟩
  choose! E pass using good
  have total : (V.biUnion E).card ≤ f.g.exceptions := by
    apply Finset.card_biUnion_le.trans
    apply (Finset.sum_le_sum (fun x hx => (pass x hx).2.2.1)).trans
    simpa only [Finset.sum_const,smul_eq_mul,Mesh.exceptions] using Nat.mul_le_mul_right f.g.k₁ small
  obtain ⟨j,clear⟩ := f.g.fine_grid c R rp i₀ _ total
  let a : f.g.Tag := (i₀,j)
  refine ⟨a,V,E,small,pass,?_,?_⟩
  · intro y lat band
    change |‖y-c‖ - f.g.theta a*R| ≤ 4*f.g.δ*R at band
    rw [← dist_eq_norm,abs_le] at band
    have upper := mul_le_mul_of_nonneg_right (f.g.range a).2 rp.le
    have inner : dist y c ≤ 1.36*R := by linarith only [upper,band.2,dr]
    have y2 : dist y c ≤ 2*R := by linarith
    obtain ⟨x,hx,close⟩ := net y ((enum y).2 ⟨y2,lat⟩)
    change dist y x < (s:ℝ)/2 at close
    refine ⟨y2,x,Finset.mem_filter.mpr ⟨hx,?_⟩,by linarith⟩
    intro flag
    have x14 : dist x c ≤ 1.4*R := by
      linarith only [inner,close,ds,dr,rp,dist_triangle x y c,dist_comm x y]
    obtain ⟨z,hz,near⟩ := cov x (Finset.mem_filter.mpr ⟨ua hx,x14,flag⟩)
    change dist x z < s at near
    have yz := dist_triangle y x z
    have low := mul_le_mul_of_nonneg_right (f.g.shift a).1 rp.le
    have high := mul_le_mul_of_nonneg_right (f.g.shift a).2 rp.le
    change f.g.base i₀ * R ≤ _ at low
    change _ ≤ (f.g.base i₀+f.g.δ)*R at high
    apply (not_le_of_gt (far z hz))
    rw [abs_le]
    constructor <;> linarith only [band.1,band.2,ds,sp,close,near,yz,low,high,
      dist_triangle z y c,dist_triangle y z c, dist_comm z y]
  · intro y band x hx z hz hy
    have ex := clear z (Finset.mem_biUnion.mpr ⟨x,hx,hz⟩)
    change |‖y-c‖ - f.g.theta a*R| ≤ 5*f.g.ξ*R at band
    rw [← dist_eq_norm,abs_le] at band
    change dist y z < (rScale d (R/f.g.Q:ℕ):ℝ)^d at hy
    apply (not_le_of_gt ex)
    change |dist z c - f.g.theta a*R| ≤ 6*f.g.ξ*R
    rw [abs_le]
    constructor <;> linarith only [band.1,band.2,sc.radius,hy,
      dist_triangle z y c,dist_triangle y z c,dist_comm z y]

/-- Counting a list with multiplicity costs one visit at a covering centre
for each entry in the band. -/
theorem count_union {X Y : Type*} (A : Finset Y) (l : List X) (p : X → Prop)
    (q : Y → X → Prop) (cover : ∀ x ∈ l, p x → ∃ y ∈ A, q y x) :
    (l.filter (fun x => p x)).length ≤ ∑ y ∈ A, (l.filter (fun x => q y x)).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have le := ih (fun z hz => cover z (List.mem_cons_of_mem _ hz))
    have eq (y) : ((x::l).filter (fun z => q y z)).length =
        (if q y x then 1 else 0)+(l.filter (fun z => q y z)).length := by
      by_cases h : q y x <;> simp [h,Nat.add_comm]
    simp_rw [eq]
    rw [Finset.sum_add_distrib]
    by_cases h : p x
    · obtain ⟨y,hy,hq⟩ := cover x (by simp) h
      have one : 1 ≤ ∑ y ∈ A, if q y x then 1 else (0:ℕ) := by
        simpa only [if_pos hq] using Finset.single_le_sum
          (f:=fun y => if q y x then 1 else (0:ℕ)) (fun _ _ => Nat.zero_le _) hy
      simpa [h,Nat.add_comm] using Nat.add_le_add one le
    · simpa [h] using le.trans (Nat.le_add_left _ (∑ y ∈ A, if q y x then 1 else (0:ℕ)))

end Family
end ORRW.Theorem11.Coupling.OuterEntrance

