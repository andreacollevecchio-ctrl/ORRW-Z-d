import CatalogueTrialInputs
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

/-- A net of actual sphere points at the precision required for tangent witnesses. -/
theorem sphere_offsets (r R : ℝ) (p : 0 < r) (le : r ≤ R) (one : 1 ≤ R) :
    ∃ S : Finset (Cell d), (S.card:ℝ) ≤ 129^d * R^(3*d) ∧
      ∀ z : Cell d, dist z 0 = 16*r → ∃ y ∈ S, dist y z ≤ (1/r^2)/2 ∧ dist y 0 = 16*r := by
  let ε := (1/r^2)/4
  have ep : 0 < ε := by unfold ε; positivity
  obtain ⟨B,sub,fin,cover⟩ := finite_cover_balls_of_compact
    (isCompact_sphere (0:Cell d) (16*r)) ep
  obtain ⟨S,ss,sep,near⟩ := exists_separated_net id ep fin.toFinset
  have sphere (y) (hy : y ∈ S) : dist y 0 = 16*r :=
    Metric.mem_sphere.mp (sub (fin.mem_toFinset.mp (ss hy)))
  refine ⟨S,?_,?_⟩
  · have pack := packing_count S 0 (16*r) ε ep (by positivity)
      (fun _ hx _ hy => sep hx hy) (fun y hy => (sphere y hy).le)
    rw [pow_mul,← mul_pow]
    apply pack.trans
    apply pow_le_pow_left₀ (by positivity)
    rw [show 2*(16*r)/ε = 128*r^3 by unfold ε; field_simp; ring]
    linarith only [one_le_pow₀ one (n:=3),pow_le_pow_left₀ p.le le 3]
  · intro z hz
    obtain ⟨u,hu,close⟩ := Set.mem_iUnion₂.mp (cover (Metric.mem_sphere.mpr hz))
    obtain ⟨y,hy,h⟩ := near u (fin.mem_toFinset.mpr hu)
    refine ⟨y,hy,?_,sphere y hy⟩
    have a : dist u y < ε := h
    have b : dist z u < ε := Metric.mem_ball.mp close
    rw [dist_comm]
    exact (dist_triangle z u y).trans (by unfold ε at a b; linarith)

/-- One common point alphabet for the two different radii, translated to each centre. -/
theorem snap_grid (hd : 1 ≤ d) :
    ∀ᶠ R : ℕ in atTop, ∃ n : ℕ, (n:ℝ) ≤ (2*129^d)*(R:ℝ)^(3*d) ∧
      ∃ point : Cell d → Fin n → Cell d, ∀ a : Option f.g.Tag, ∀ x z : Cell d,
        dist z x = 16*(f.scale R a:ℝ) →
        ∃ j, dist (point x j) z ≤ (1/(f.scale R a:ℝ)^2)/2 ∧
          dist (point x j) x = 16*(f.scale R a:ℝ) := by
  obtain ⟨m,_,sm⟩ := rScale_between hd 1
  filter_upwards [f.scales hd 0 le_rfl, eventually_ge_atTop m, eventually_ge_atTop 1]
    with R sc hr h
  have one : (1:ℝ) ≤ R := by exact_mod_cast h
  have p : 0 < R/f.g.Q := lt_of_lt_of_le (by decide) sc.sp
  obtain ⟨B,b,coarse⟩ := sphere_offsets (d:=d) ((R/f.g.Q:ℕ):ℝ) R
    (by exact_mod_cast p) (by exact_mod_cast Nat.div_le_self ..) one
  obtain ⟨A,a,fine⟩ := sphere_offsets (d:=d) _ R sc.rp (by exact_mod_cast (sm R hr).2.le) one
  let S := A ∪ B
  let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  refine ⟨S.card,?_,fun x j => (e.symm j).val+x,?_⟩
  · have sz : (S.card:ℝ) ≤ A.card + (B.card:ℝ) := by exact_mod_cast Finset.card_union_le A B
    linarith
  · intro tag x z hz
    have eq : dist (z-x) 0 = 16*(f.scale R tag:ℝ) := by
      rw [dist_zero_right,← dist_eq_norm,hz]
    obtain ⟨y,hy,close,rad⟩ : ∃ y ∈ S, dist y (z-x) ≤ (1/(f.scale R tag:ℝ)^2)/2 ∧
        dist y 0 = 16*(f.scale R tag:ℝ) := by
      cases tag with
      | none =>
        obtain ⟨y,hy,q⟩ := coarse _ eq
        exact ⟨y,Finset.mem_union_right _ hy,q⟩
      | some t =>
        obtain ⟨y,hy,q⟩ := fine _ eq
        exact ⟨y,Finset.mem_union_left _ hy,q⟩
    refine ⟨e ⟨y,hy⟩,?_⟩
    simp only [e.symm_apply_apply]
    rw [← dist_sub_right (y+x) z x,add_sub_cancel_right,dist_eq_norm (y+x),add_sub_cancel_right]
    exact ⟨close,by rwa [dist_zero_right] at rad⟩

end Family
end ORRW.Theorem11.Coupling.OuterEntrance

