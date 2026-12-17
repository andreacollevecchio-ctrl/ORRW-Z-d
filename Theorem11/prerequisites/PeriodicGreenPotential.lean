import MarkedReturnBound
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension
import Mathlib.Analysis.PSeries

open scoped BigOperators Classical ENNReal InnerProductSpace
open Set

namespace ORRW.Theorem11.Occupation

open ProposalArrays

variable {G I L : Type*} [AddCommGroup G]

/-- The endpoint of a labelled proposal in the unreinforced table.
Unused labels keep the vertex fixed and have zero gradient. -/
def proposalEndpoint (T : Table G I L) (p : (G × I) × L) : G × I :=
  match T p.1.2 p.2 with
  | none => p.1
  | some (d,j) => (p.1.1+d,j)

/-- Reversal of the directed copies of edges, including unused labels. -/
structure ReversibleProposalTable (T : Table G I L) where
  reverse : ((G × I) × L) ≃ ((G × I) × L)
  origin_reverse : ∀ p, (reverse p).1 = proposalEndpoint T p
  endpoint_reverse : ∀ p, proposalEndpoint T (reverse p) = p.1

/-- Lift the reverse-label permutation at the type level to the entire
periodic graph, translating the cell by the displacement of the label. -/
def reversibleProposalOfLabelReversal (T : Table G I L) (rev : I × L ≃ I × L)
    (involutive : Function.Involutive rev)
    (reverseType : ∀ p : I × L, (rev p).1 = (move T p.1 p.2).2)
    (reverseMove : ∀ p : I × L, (move T (rev p).1 (rev p).2).1 = -(move T p.1 p.2).1) :
    ReversibleProposalTable T := by
  let reverse : ((G × I) × L) ≃ ((G × I) × L) :=
    { toFun := fun p =>
        let l := rev (p.1.2,p.2)
        ((p.1.1+(move T p.1.2 p.2).1,l.1),l.2)
      invFun := fun p =>
        let l := rev.symm (p.1.2,p.2)
        ((p.1.1-(move T l.1 l.2).1,l.1),l.2)
      left_inv := by rintro ⟨⟨x,i⟩,l⟩; simp
      right_inv := by rintro ⟨⟨x,i⟩,l⟩; simp }
  have endpoint (p : (G × I) × L) :
      proposalEndpoint T p = (p.1.1+(move T p.1.2 p.2).1,(move T p.1.2 p.2).2) := by
    cases ht : T p.1.2 p.2 <;> simp [proposalEndpoint,move,ht]
  refine ⟨reverse, ?_, ?_⟩
  · intro p
    rw [endpoint]
    exact Prod.ext rfl (reverseType (p.1.2,p.2))
  · intro p
    rw [endpoint]
    change (p.1.1+(move T p.1.2 p.2).1+(move T (rev (p.1.2,p.2)).1 (rev (p.1.2,p.2)).2).1,
      (move T (rev (p.1.2,p.2)).1 (rev (p.1.2,p.2)).2).2) = p.1
    refine Prod.ext ?_ ?_
    · rw [reverseMove,add_neg_cancel_right]
    · rw [← reverseType, involutive]

private abbrev DirichletSpace (G I L : Type*) := lp (fun _ : (G × I) × L => ℝ) 2

section Dirichlet

variable [Fintype L] {T : Table G I L}

private theorem gradientSupport (R : ReversibleProposalTable T) (f : (G × I) →₀ ℝ) :
    Set.Finite {p : (G × I) × L | f p.1 - f (proposalEndpoint T p) ≠ 0} := by
  let S : Set ((G × I) × L) := (↑f.support : Set (G × I)) ×ˢ Set.univ
  have fin : S.Finite := f.support.finite_toSet.prod Set.finite_univ
  refine (fin.union (fin.preimage R.reverse.injective.injOn)).subset ?_
  intro p hp
  by_contra no
  have h₁ : f p.1 = 0 := Finsupp.not_mem_support_iff.mp (fun h => no (Or.inl ⟨h,Set.mem_univ _⟩))
  have h₂ : f (proposalEndpoint T p) = 0 := Finsupp.not_mem_support_iff.mp (fun h =>
    no (Or.inr ⟨(R.origin_reverse p).symm ▸ h,Set.mem_univ _⟩))
  exact hp (by rw [h₁,h₂,sub_self])

/-- The unweighted gradient on directed proposals. Each undirected edge
has two directed copies. -/
noncomputable def proposalGradient (R : ReversibleProposalTable T) :
    ((G × I) →₀ ℝ) →ₗ[ℝ] DirichletSpace G I L where
  toFun f := ⟨fun p => f p.1 - f (proposalEndpoint T p),
    (memℓp_zero (gradientSupport R f)).of_exponent_ge (zero_le _)⟩
  map_add' f g := by
    ext p
    change (f p.1 + g p.1) - (f (proposalEndpoint T p) + g (proposalEndpoint T p)) =
      (f p.1 - f (proposalEndpoint T p)) + (g p.1 - g (proposalEndpoint T p))
    ring
  map_smul' r f := by
    ext p
    change r * f p.1 - r * f (proposalEndpoint T p) = r * (f p.1 - f (proposalEndpoint T p))
    ring

@[simp] theorem proposalGradient_apply (R : ReversibleProposalTable T)
    (f : (G × I) →₀ ℝ) (p : (G × I) × L) :
    proposalGradient R f p = f p.1 - f (proposalEndpoint T p) := rfl

theorem proposalGradient_norm_sq (R : ReversibleProposalTable T) (f : (G × I) →₀ ℝ) :
    ‖proposalGradient R f‖^2 = ∑' p, (f p.1-f (proposalEndpoint T p))^2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2:ℝ≥0∞).toReal) (proposalGradient R f)
  simpa [Real.rpow_two, Real.norm_eq_abs, sq_abs] using h

/-- Uniform boundedness of point evaluation in the Dirichlet norm. -/
def BoundedProposalEvaluation (R : ReversibleProposalTable T) (C : ℝ) : Prop :=
  ∀ (f : (G × I) →₀ ℝ) (v : G × I), |f v| ≤ C * ‖proposalGradient R f‖

private noncomputable def proposalCoordinate (p : (G × I) × L) :
    DirichletSpace G I L →L[ℝ] ℝ :=
  (show DirichletSpace G I L →ₗ[ℝ] ℝ from
    { toFun := fun g => g p
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).mkContinuous 1 (fun g => by
        simpa only [one_mul] using lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞) ≠ 0) g p)

omit [AddCommGroup G] [Fintype L] in
private theorem proposalCoordinate_apply (p : (G × I) × L) (g : DirichletSpace G I L) :
    proposalCoordinate p g = g p := rfl

private theorem eval_extension (R : ReversibleProposalTable T) (C : ℝ) (C0 : 0 ≤ C)
    (bound : BoundedProposalEvaluation R C) (v : G × I) :
    ∃ e : DirichletSpace G I L →L[ℝ] ℝ, ‖e‖ ≤ C ∧ ∀ f, e (proposalGradient R f) = f v := by
  let D := proposalGradient R
  have inj : Function.Injective D := by
    intro f g eq
    ext x
    have zero : D (f-g) = 0 := by rw [map_sub, eq, sub_self]
    have h := bound (f-g) x
    change |f x-g x| ≤ C*‖D (f-g)‖ at h
    rwa [zero, norm_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at h
  let iso := LinearEquiv.ofInjective D inj
  let e := ((Finsupp.lapply v).comp iso.symm.toLinearMap)
  have eb (x : LinearMap.range D) : ‖e x‖ ≤ C*‖x‖ := by
    have h := bound (iso.symm x) v
    change |(iso.symm x) v| ≤ C*‖D (iso.symm x)‖ at h
    rw [LinearEquiv.ofInjective_symm_apply] at h
    exact h
  let E := e.mkContinuous C eb
  obtain ⟨F, same, normE⟩ := Real.exists_extension_norm_eq (LinearMap.range D) E
  refine ⟨F, normE ▸ (LinearMap.mkContinuous_norm_le e C0 eb), ?_⟩
  intro f
  simpa [E,e] using same (iso f)

private theorem eval_difference (R : ReversibleProposalTable T)
    (ev : (G × I) → DirichletSpace G I L →L[ℝ] ℝ)
    (ev_eq : ∀ v f, ev v (proposalGradient R f) = f v)
    (p : (G × I) × L) {y : DirichletSpace G I L}
    (hy : y ∈ (LinearMap.range (proposalGradient R)).topologicalClosure) :
    ev p.1 y - ev (proposalEndpoint T p) y = y p := by
  let S : Set (DirichletSpace G I L) :=
    {x | (ev p.1 - ev (proposalEndpoint T p)) x = proposalCoordinate p x}
  have closed : IsClosed S := isClosed_eq (ev p.1 - ev (proposalEndpoint T p)).continuous
    (proposalCoordinate p).continuous
  have base : (↑(LinearMap.range (proposalGradient R)) : Set (DirichletSpace G I L)) ⊆ S := by
    rintro y ⟨f,rfl⟩
    simp [S, ev_eq, proposalCoordinate_apply]
  exact closure_minimal base closed hy

omit [AddCommGroup G] [Fintype L] in
private theorem dirichlet_norm_sq (y : DirichletSpace G I L) : ‖y‖^2 = ∑' p, (y p)^2 := by
  simpa [Real.rpow_two, Real.norm_eq_abs, sq_abs] using
    (lp.norm_rpow_eq_tsum (by norm_num : 0 < (2:ℝ≥0∞).toReal) y)

omit [AddCommGroup G] [Fintype L] in
private theorem dirichlet_sq_summable (y : DirichletSpace G I L) :
    Summable (fun p => (y p)^2) := by
  simpa [Real.rpow_two, Real.norm_eq_abs, sq_abs] using
    ((memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)).mp (lp.memℓp y))

omit [AddCommGroup G] in
private theorem sum_origin (y : DirichletSpace G I L) (v : G × I) :
    (∑' p, if p.1 = v then y p else 0) = ∑ l : L, y (v,l) := by
  let e : L ↪ (G × I) × L := ⟨fun l => (v,l), fun _ _ eq => congrArg Prod.snd eq⟩
  rw [tsum_eq_sum (s := Finset.univ.map e), Finset.sum_map]
  · simp [e]
  · intro p hp
    by_cases h : p.1 = v
    · exact (hp (Finset.mem_map.mpr ⟨p.2, Finset.mem_univ _, Prod.ext h.symm rfl⟩)).elim
    · simp [h]

private theorem dirichlet_inner_single (R : ReversibleProposalTable T) (y : DirichletSpace G I L)
    (anti : ∀ p, y (R.reverse p) = -y p) (v : G × I) :
    ⟪y, proposalGradient R (Finsupp.single v 1)⟫_ℝ = 2 * ∑ l : L, y (v,l) := by
  let f (p : (G × I) × L) : ℝ := if p.1 = v then y p else 0
  have summableF : Summable f := by
    let e : L ↪ (G × I) × L := ⟨fun l => (v,l), fun _ _ eq => congrArg Prod.snd eq⟩
    refine summable_of_ne_finset_zero (s := Finset.univ.map e) ?_
    intro p hp
    by_cases h : p.1 = v
    · exact (hp (Finset.mem_map.mpr ⟨p.2,Finset.mem_univ _,Prod.ext h.symm rfl⟩)).elim
    · simp [f,h]
  have comp : Summable (f ∘ R.reverse) := R.reverse.summable_iff.mpr summableF
  rw [lp.inner_eq_tsum]
  have point (p : (G × I) × L) :
      ⟪y p, proposalGradient R (Finsupp.single v 1) p⟫_ℝ = f p + f (R.reverse p) := by
    rw [RCLike.inner_apply', RCLike.conj_to_real, proposalGradient_apply]
    rw [Finsupp.single_apply, Finsupp.single_apply]
    have flag (x : G × I) : (if v = x then (1:ℝ) else 0) = if x = v then 1 else 0 := by
      by_cases h : x = v
      · simp [h]
      · simp [h, Ne.symm h]
    rw [flag p.1, flag (proposalEndpoint T p)]
    simp only [f, R.origin_reverse, anti]
    by_cases h₁ : p.1 = v <;> by_cases h₂ : proposalEndpoint T p = v <;>
      simp [h₁,h₂]
  simp_rw [point]
  change (∑' i : (G × I) × L, (f i + (f ∘ R.reverse) i)) = _
  rw [Summable.tsum_add summableF comp]
  change (∑' p, f p) + (∑' p, f (R.reverse p)) = _
  rw [R.reverse.tsum_eq f, two_mul, sum_origin]

omit [Fintype L] in
private theorem undirected_energy_le (T : Table G I L)
    (g : G × I → ℝ) (y : DirichletSpace G I L)
    (diff : ∀ p, g p.1 - g (proposalEndpoint T p) = 2*y p)
    (S : Finset (Sym2 (G × I))) (edges : ∀ e ∈ S, IsProposalEdge T e) :
    (∑ e ∈ S, (cellPotentialGradient g e)^2) ≤ 4*‖y‖^2 := by
  have chooseBond (e : ↥S) : ∃ p : (G × I) × L, s(p.1,proposalEndpoint T p) = e.val := by
    obtain ⟨x,i,l,d,j,step,eq⟩ := edges e.val e.property
    exact ⟨((x,i),l), by simpa [proposalEndpoint, step] using eq.symm⟩
  choose bond bond_spec using chooseBond
  have inj : Function.Injective bond := by
    intro e f eq
    apply Subtype.ext
    rw [← bond_spec e, ← bond_spec f, eq]
  let b : ↥S ↪ (G × I) × L := ⟨bond,inj⟩
  have grad (e : ↥S) : (cellPotentialGradient g e.val)^2 = 4*(y (b e))^2 := by
    rw [← bond_spec e]
    change |g (proposalEndpoint T (b e))-g (b e).1|^2 = _
    rw [sq_abs, ← neg_sub, diff]
    ring
  calc
    _ = ∑ e ∈ S.attach, (cellPotentialGradient g e.val)^2 := (Finset.sum_attach S _).symm
    _ = 4 * ∑ p ∈ S.attach.map b, (y p)^2 := by
      rw [Finset.sum_map, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun e _ => grad e)
    _ ≤ 4*‖y‖^2 := by
      rw [dirichlet_norm_sq]
      exact mul_le_mul_of_nonneg_left
        (Summable.sum_le_tsum _ (fun _ _ => sq_nonneg _) (dirichlet_sq_summable y)) (by norm_num)

/-- The Dirichlet-space Riesz construction for a reversible proposal table.
The point-evaluation bound is the only analytic input. -/
theorem vertexGreenPotentialOfEvaluation (R : ReversibleProposalTable T) (C : ℝ) (C0 : 0 ≤ C)
    (bound : BoundedProposalEvaluation R C) (root : G × I) :
    ∃ g : G × I → ℝ, (∀ v, |g v| ≤ 2*C^2) ∧
      (∀ v, (∑ l : L, (g (proposalEndpoint T (v,l))-g v)) =
        -(if v = root then 1 else 0)) ∧
      (∀ S : Finset (Sym2 (G × I)), (∀ e ∈ S, IsProposalEdge T e) →
        (∑ e ∈ S, (cellPotentialGradient g e)^2) ≤ 4*C^2) := by
  choose ev ev_bound ev_eq using fun v => eval_extension R C C0 bound v
  let H := (LinearMap.range (proposalGradient R)).topologicalClosure
  letI : CompleteSpace H := (LinearMap.range (proposalGradient R)).isClosed_topologicalClosure.completeSpace_coe
  let evalRoot : NormedSpace.Dual ℝ H := (ev root).comp H.subtypeL
  let y : H := (InnerProductSpace.toDual ℝ H).symm evalRoot
  have ybound : ‖y‖ ≤ C := by
    change ‖(InnerProductSpace.toDual ℝ H).symm evalRoot‖ ≤ C
    rw [LinearIsometryEquiv.norm_map]
    exact evalRoot.opNorm_le_bound C0 (fun v =>
      ((ev root).le_opNorm (v : DirichletSpace G I L)).trans
        (mul_le_mul_of_nonneg_right (ev_bound root) (norm_nonneg _)))
  let g (v : G × I) := 2 * ev v (y : DirichletSpace G I L)
  have line (p : (G × I) × L) :
      ev p.1 (y : DirichletSpace G I L) -
        ev (proposalEndpoint T p) (y : DirichletSpace G I L) = (y : DirichletSpace G I L) p :=
    eval_difference R ev ev_eq p y.property
  have diff (p : (G × I) × L) :
      g p.1 - g (proposalEndpoint T p) = 2*(y : DirichletSpace G I L) p := by
    dsimp only [g]
    rw [← mul_sub, line]
  refine ⟨g, ?_, ?_, ?_⟩
  · intro v
    have h := ((ev v).le_opNorm (y : DirichletSpace G I L)).trans
      (mul_le_mul (ev_bound v) ybound (norm_nonneg _) C0)
    simpa [g, abs_mul, Real.norm_eq_abs, pow_two, mul_assoc] using
      mul_le_mul_of_nonneg_left h (by norm_num : 0 ≤ (2:ℝ))
  · intro v
    let f := Finsupp.single v (1:ℝ)
    let df : H := ⟨proposalGradient R f, Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ f)⟩
    have riesz : ⟪(y : DirichletSpace G I L), proposalGradient R f⟫_ℝ = f root := by
      change ⟪y,df⟫_ℝ = f root
      rw [show ⟪y,df⟫_ℝ = evalRoot df from InnerProductSpace.toDual_symm_apply]
      exact ev_eq root f
    have anti (p : (G × I) × L) :
        (y : DirichletSpace G I L) (R.reverse p) = -(y : DirichletSpace G I L) p := by
      have reverse := line (R.reverse p)
      rw [R.origin_reverse, R.endpoint_reverse] at reverse
      linarith only [line p,reverse]
    rw [dirichlet_inner_single R _ anti v] at riesz
    have hl (l : L) : g (proposalEndpoint T (v,l))-g v =
        -(2*(y : DirichletSpace G I L) (v,l)) := by linarith only [diff (v,l)]
    simp_rw [hl]
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, riesz]
    simp [f, Finsupp.single_apply, eq_comm]
  · intro S edges
    exact (undirected_energy_le T g y diff S edges).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ybound 2) (by norm_num))

/-- Supply the Green potential required by the marked-window theorem from
the point-evaluation inequality, with constants independent of the cell. -/
theorem cellGreenPotentialOfEvaluation [Fintype I] (R : ReversibleProposalTable T)
    (C : ℝ) (C0 : 0 ≤ C) (bound : BoundedProposalEvaluation R C) (u : G) :
    Nonempty (CellGreenPotential T u (Fintype.card I * (2*C^2)) ((Fintype.card I : ℝ)^2 * (4*C^2))) := by
  choose g bounded lap energy using fun i : I => vertexGreenPotentialOfEvaluation R C C0 bound (u,i)
  refine ⟨cellGreenPotentialOfVertexPotentials T u _ _ g bounded ?_ energy⟩
  intro i x j
  refine (Finset.sum_congr rfl ?_).trans (lap i (x,j))
  intro l _
  cases ht : T j l <;> simp [proposalEndpoint,ht]

end Dirichlet

section Lattice

private noncomputable def rectSum (f : ℕ → ℕ → ℝ) (m k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range k, f i j

private noncomputable def rectMean (f : ℕ → ℕ → ℝ) (m k : ℕ) : ℝ :=
  rectSum f m k / ((k:ℝ)*m)

private theorem rectSum_swap (f : ℕ → ℕ → ℝ) (m k : ℕ) :
    rectSum f m k = rectSum (fun j i => f i j) k m :=
  Finset.sum_comm

private theorem rectMean_swap (f : ℕ → ℕ → ℝ) (m k : ℕ) :
    rectMean f m k = rectMean (fun j i => f i j) k m := by
  unfold rectMean rectSum
  rw [Finset.sum_comm, mul_comm]

private theorem rectMean_as_means (f : ℕ → ℕ → ℝ) (m k : ℕ) :
    rectMean f m k =
      (∑ i ∈ Finset.range m, (∑ j ∈ Finset.range k, f i j) / (k:ℝ)) / (m:ℝ) := by
  rw [← Finset.sum_div, div_div]
  rfl

private theorem mean_widen (f : ℕ → ℝ) (k : ℕ) (hk : 0 < k) :
    (∑ j ∈ Finset.range k, f j) / (k:ℝ) -
    (∑ j ∈ Finset.range (k+1), f j) / ((k:ℝ)+1) =
    (∑ j ∈ Finset.range k, ((j:ℝ)+1)/((k:ℝ)+1)*(f j-f (j+1))) / (k:ℝ) := by
  have tel (m : ℕ) : (∑ j ∈ Finset.range m, ((j:ℝ)+1)*(f j-f (j+1))) =
      (∑ j ∈ Finset.range m, f j) - (m:ℝ)*f m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; push_cast; ring
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  have fact : (∑ j ∈ Finset.range k, ((j:ℝ)+1)/((k:ℝ)+1)*(f j-f (j+1))) =
      (∑ j ∈ Finset.range k, ((j:ℝ)+1)*(f j-f (j+1))) / ((k:ℝ)+1) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [fact, tel, Finset.sum_range_succ]
  field_simp
  ring

private theorem rectMean_widen_right (f : ℕ → ℕ → ℝ) (m k : ℕ) (hk : 0 < k) :
    rectMean f m k - rectMean f m (k+1) =
      rectMean (fun i j => ((j:ℝ)+1)/((k:ℝ)+1)*(f i j-f i (j+1))) m k := by
  simp only [rectMean_as_means, Nat.cast_add, Nat.cast_one, ← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => mean_widen (f i) k hk)

private theorem weighted_rectMean_bound (c f : ℕ → ℕ → ℝ) (m k : ℕ) (hm : 0 < m) (hmk : m ≤ k)
    (hc : ∀ i < m, ∀ j < k, |c i j| ≤ 1) :
    |rectMean (fun i j => c i j*f i j) m k| ≤ Real.sqrt (rectSum (fun i j => (f i j)^2) m k) / m := by
  let S := (Finset.range m).product (Finset.range k)
  let U : ℝ := (k:ℝ)*m
  let E := ∑ p ∈ S, (f p.1 p.2)^2
  have hp : 0 < U := by
    have hk : 0 < k := hm.trans_le hmk
    exact mul_pos (by exact_mod_cast hk) (by exact_mod_cast hm)
  have card : (S.card : ℝ) = U := by simp [S,U,mul_comm]
  have rows : (∑ p ∈ S, (c p.1 p.2)^2) ≤ U := by
    rw [← card]
    simpa using (Finset.sum_le_sum fun (p : ℕ × ℕ) (hp : p ∈ S) =>
      show (c p.1 p.2)^2 ≤ 1 from by
        have bounds := Finset.mem_product.mp hp
        nlinarith only [hc p.1 (Finset.mem_range.mp bounds.1) p.2 (Finset.mem_range.mp bounds.2),
          abs_nonneg (c p.1 p.2), sq_abs (c p.1 p.2)])
  have E0 : 0 ≤ E := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have cs := Finset.sum_mul_sq_le_sq_mul_sq S (fun p => c p.1 p.2) (fun p => f p.1 p.2)
  have est := Real.sqrt_le_sqrt (cs.trans (mul_le_mul_of_nonneg_right rows E0))
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hp.le] at est
  have mpos : (0:ℝ) < m := by exact_mod_cast hm
  have mroot : (m:ℝ) ≤ Real.sqrt U := (Real.le_sqrt mpos.le hp.le).2 (by
    dsimp [U]
    nlinarith only [mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ k by exact_mod_cast hmk) mpos.le])
  have hroot : 0 < Real.sqrt U := Real.sqrt_pos_of_pos hp
  rw [show rectSum (fun i j => (f i j)^2) m k = E by
    simp [rectSum,E,S,Finset.sum_product]]
  calc
    _ = |∑ p ∈ S, c p.1 p.2*f p.1 p.2| / U := by
      simp [rectMean,rectSum,U,S,Finset.sum_product,abs_div,abs_of_pos hp]
    _ ≤ Real.sqrt U * Real.sqrt E / U := div_le_div_of_nonneg_right est hp.le
    _ = Real.sqrt E / Real.sqrt U := by
      have sq := Real.sq_sqrt hp.le
      field_simp
      linear_combination Real.sqrt E * sq
    _ ≤ _ := div_le_div_of_nonneg_left (Real.sqrt_nonneg _) mpos mroot

private theorem rectMean_sub (f g : ℕ → ℕ → ℝ) (m k : ℕ) :
    rectMean f m k-rectMean g m k = rectMean (fun i j => f i j-g i j) m k := by
  simp [rectMean, rectSum, Finset.sum_sub_distrib, sub_div]

private abbrev Triple := ℕ × ℕ × ℕ

private def dx (f : ℕ → ℕ → ℕ → ℝ) (p : Triple) : ℝ :=
  f p.1 p.2.1 p.2.2 - f (p.1+1) p.2.1 p.2.2

private def dy (f : ℕ → ℕ → ℕ → ℝ) (p : Triple) : ℝ :=
  f p.1 p.2.1 p.2.2 - f p.1 (p.2.1+1) p.2.2

private def dz (f : ℕ → ℕ → ℕ → ℝ) (p : Triple) : ℝ :=
  f p.1 p.2.1 p.2.2 - f p.1 p.2.1 (p.2.2+1)

private theorem layers_le_tsum (D : Triple → ℝ) (summable : Summable (fun p => (D p)^2))
    (N shift : ℕ) (m k : ℕ → ℕ) :
    (∑ n ∈ Finset.range N, rectSum (fun i j => (D (n+shift,i,j))^2) (m n) (k n)) ≤
      ∑' p, (D p)^2 := by
  let S := (Finset.range N).sigma (fun n => (Finset.range (m n)).product (Finset.range (k n)))
  let e : (Σ _ : ℕ, ℕ × ℕ) ↪ Triple :=
    ⟨fun p => (p.1+shift,p.2), fun ⟨n,p⟩ ⟨n',p'⟩ eq =>
      have h₁ : n = n' := Nat.add_right_cancel (congrArg Prod.fst eq)
      have h₂ : p = p' := congrArg Prod.snd eq
      h₁ ▸ h₂ ▸ rfl⟩
  calc
    _ = ∑ p ∈ S.map e, (D p)^2 := by
      simp [S,e,rectSum,Finset.sum_map,Finset.sum_sigma,Finset.sum_product]
    _ ≤ _ := Summable.sum_le_tsum _ (fun _ _ => sq_nonneg _) summable

private noncomputable def layerWeight (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹

private theorem layerWeight_summable : Summable (fun n => (layerWeight n)^2) := by
  have h : Summable (fun n : ℕ => ((n:ℝ)^2)⁻¹) := Real.summable_nat_pow_inv.mpr (by norm_num)
  simpa [layerWeight, Nat.cast_add, Nat.cast_one, inv_pow] using (summable_nat_add_iff 1).mpr h

private noncomputable def rayConstant : ℝ := 3*Real.sqrt (∑' n, (layerWeight n)^2)

private theorem sum_layer_bounds (b : ℕ → ℝ) (N : ℕ) (E : ℝ)
    (nonneg : ∀ n, 0 ≤ b n) (hb : (∑ n ∈ Finset.range N, b n) ≤ E) :
    (∑ n ∈ Finset.range N, layerWeight n * Real.sqrt (b n)) ≤
      Real.sqrt (∑' n, (layerWeight n)^2) * Real.sqrt E := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) layerWeight (fun n => Real.sqrt (b n))
  simp only [Real.sq_sqrt (nonneg _)] at cs
  have weight :=
    Summable.sum_le_tsum (Finset.range N) (fun n _ => sq_nonneg (layerWeight n)) layerWeight_summable
  have est := Real.sqrt_le_sqrt (cs.trans (mul_le_mul weight hb
    (Finset.sum_nonneg (fun n _ => nonneg n)) (tsum_nonneg (fun n => sq_nonneg (layerWeight n)))))
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (tsum_nonneg (fun n => sq_nonneg (layerWeight n)))] at est
  exact (le_abs_self _).trans est

/-- Point evaluation on the positive three-dimensional coordinate orthant.
The expanding square averages telescope, and the reciprocal side lengths
are square summable. -/
private theorem orthant_point_bound (f : ℕ → ℕ → ℕ → ℝ) (N : ℕ) (zero : ∀ i j, f N i j = 0)
    (E : ℝ) (hx : Summable (fun p => (dx f p)^2)) (hy : Summable (fun p => (dy f p)^2))
    (hz : Summable (fun p => (dz f p)^2))
    (ex : (∑' p, (dx f p)^2) ≤ E) (ey : (∑' p, (dy f p)^2) ≤ E)
    (ez : (∑' p, (dz f p)^2) ≤ E) :
    |f 0 0 0| ≤ rayConstant*Real.sqrt E := by
  let A n := rectMean (f n) (n+1) (n+1)
  let X n := rectSum (fun i j => (dx f (n,i,j))^2) (n+1) (n+1)
  let Y n := rectSum (fun i j => (dy f (n+1,i,j))^2) (n+1) (n+1)
  let Z n := rectSum (fun i j => (dz f (n+1,i,j))^2) (n+2) (n+1)
  have step (n : ℕ) : |A n-A (n+1)| ≤
      layerWeight n * Real.sqrt (X n) + layerWeight n * Real.sqrt (Y n) +
        layerWeight n * Real.sqrt (Z n) := by
    let m := n+1
    have hm : 0<m := by dsimp [m]; omega
    let A₁ := rectMean (f (n+1)) m m
    let A₂ := rectMean (f (n+1)) (m+1) m
    have coeff (i : ℕ) (hi : i<m) : |((i:ℝ)+1)/((m:ℝ)+1)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
      exact_mod_cast (show i+1 ≤ m+1 by omega)
    have x : |A n-A₁| ≤ Real.sqrt (X n)/m := by
      change |rectMean (f n) m m-rectMean (f (n+1)) m m| ≤ _
      rw [rectMean_sub]
      simpa [X,dx,m] using weighted_rectMean_bound (fun _ _ => 1)
        (fun i j => dx f (n,i,j)) m m hm le_rfl (by simp)
    have y : |A₁-A₂| ≤ Real.sqrt (Y n)/m := by
      dsimp [A₁,A₂]
      calc
        _ = |rectMean (fun j i => f (n+1) i j) m m -
            rectMean (fun j i => f (n+1) i j) m (m+1)| := by rw [rectMean_swap (f (n+1)) m m, rectMean_swap (f (n+1)) (m+1) m]
        _ ≤ _ := by
          rw [rectMean_widen_right _ _ _ hm]
          have b := weighted_rectMean_bound (fun _ i => ((i:ℝ)+1)/((m:ℝ)+1))
            (fun j i => dy f (n+1,i,j)) m m hm le_rfl (fun _ _ i hi => coeff i hi)
          rw [rectSum_swap] at b
          exact b
    have z : |A₂-A (n+1)| ≤ Real.sqrt (Z n)/m := by
      change |rectMean (f (n+1)) (m+1) m-rectMean (f (n+1)) (m+1) (m+1)| ≤ _
      rw [rectMean_widen_right _ _ _ hm, rectMean_swap]
      have b := weighted_rectMean_bound (fun j _ => ((j:ℝ)+1)/((m:ℝ)+1))
        (fun j i => dz f (n+1,i,j)) m (m+1) hm (Nat.le_succ m) (fun j hj _ _ => coeff j hj)
      rw [rectSum_swap] at b
      exact b
    calc
      _ = |(A n-A₁)+(A₁-A₂)+(A₂-A (n+1))| := by congr 1; ring
      _ ≤ |A n-A₁|+|A₁-A₂|+|A₂-A (n+1)| :=
        (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
      _ ≤ _ := by
        simpa [layerWeight,m,div_eq_inv_mul] using add_le_add (add_le_add x y) z
  have ax : (∑ n ∈ Finset.range N, X n) ≤ E := (layers_le_tsum (dx f) hx N 0 _ _).trans ex
  have ay : (∑ n ∈ Finset.range N, Y n) ≤ E := (layers_le_tsum (dy f) hy N 1 _ _).trans ey
  have az : (∑ n ∈ Finset.range N, Z n) ≤ E := (layers_le_tsum (dz f) hz N 1 _ _).trans ez
  have boundX := sum_layer_bounds X N E (fun n => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _) ax
  have boundY := sum_layer_bounds Y N E (fun n => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _) ay
  have boundZ := sum_layer_bounds Z N E (fun n => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _) az
  have tel (m : ℕ) : (∑ n ∈ Finset.range m, (A n-A (n+1))) = A 0-A m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  calc
    _ = |∑ n ∈ Finset.range N, (A n-A (n+1))| := by
      rw [tel]
      simp [A, rectMean, rectSum, zero, Finset.sum_range_succ]
    _ ≤ ∑ n ∈ Finset.range N, |A n-A (n+1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.range N, (layerWeight n * Real.sqrt (X n) +
        layerWeight n * Real.sqrt (Y n) + layerWeight n * Real.sqrt (Z n)) :=
      Finset.sum_le_sum (fun n _ => step n)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      dsimp [rayConstant]
      linarith only [boundX,boundY,boundZ]

end Lattice

section Transfer

/-- A finite path from type `i` at the origin to the same type at the
translated cell. Its directed labels are kept in the path data. -/
structure ProposalTranslationPath (T : Table G I L) (i : I) (d : G) where
  length : ℕ
  atVertex : ℕ → G × I
  label : ℕ → L
  start : atVertex 0 = (0,i)
  finish : atVertex length = (d,i)
  step : ∀ j < length, proposalEndpoint T (atVertex j,label j) = atVertex (j+1)

/-- Connectedness for the periodic graph represented by the proposal table. -/
def ProposalTableConnected (T : Table G I L) : Prop :=
  ∀ x y : G × I, Relation.ReflTransGen (fun v w => ∃ l, proposalEndpoint T (v,l) = w) x y

private theorem proposal_path_of_reachable [Nonempty L] (T : Table G I L) {x y : G × I}
    (path : Relation.ReflTransGen (fun v w => ∃ l, proposalEndpoint T (v,l) = w) x y) :
    ∃ (n : ℕ) (v : ℕ → G × I) (l : ℕ → L), v 0 = x ∧ v n = y ∧
      ∀ j < n, proposalEndpoint T (v j,l j) = v (j+1) := by
  induction path with
  | refl => exact ⟨0,fun _ => x,fun _ => Classical.choice inferInstance,rfl,rfl,by simp⟩
  | @tail z y _ edge ih =>
    obtain ⟨l,hl⟩ := edge
    obtain ⟨n,v,r,start,finish,step⟩ := ih
    refine ⟨n+1,fun j => if j ≤ n then v j else y,fun j => if j < n then r j else l,
      by simpa using start,by simp,?_⟩
    intro j hj
    by_cases h : j < n
    · simpa only [if_pos h, if_pos h.le, if_pos (by omega : j+1 ≤ n)] using step j h
    · obtain rfl : j = n := by omega
      simp [finish,hl]

/-- Connectedness provides the fixed translation path for each coordinate. -/
theorem proposalTranslationPathOfConnected [Nonempty L] {T : Table G I L}
    (connected : ProposalTableConnected T) (i : I) (d : G) : Nonempty (ProposalTranslationPath T i d) := by
  obtain ⟨n,v,l,start,finish,step⟩ := proposal_path_of_reachable T (connected (0,i) (d,i))
  exact ⟨⟨n,v,l,start,finish,step⟩⟩

private def shiftVertex (x : G) (v : G × I) : G × I := (x+v.1,v.2)

private theorem proposalEndpoint_shift (T : Table G I L) (x : G) (v : G × I) (l : L) :
    proposalEndpoint T (shiftVertex x v,l) = shiftVertex x (proposalEndpoint T (v,l)) := by
  cases h : T v.2 l <;> simp [proposalEndpoint,shiftVertex,h,add_assoc]

private theorem translated_path_telescope [Fintype L] {T : Table G I L}
    (R : ReversibleProposalTable T) {i : I} {d : G} (P : ProposalTranslationPath T i d)
    (f : (G × I) →₀ ℝ) (x : G) :
    (∑ j ∈ Finset.range P.length, proposalGradient R f (shiftVertex x (P.atVertex j),P.label j)) =
      f (x,i)-f (x+d,i) := by
  have tel (n : ℕ) (hn : n ≤ P.length) :
      (∑ j ∈ Finset.range n, proposalGradient R f (shiftVertex x (P.atVertex j),P.label j)) =
      f (shiftVertex x (P.atVertex 0))-f (shiftVertex x (P.atVertex n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih (by omega), proposalGradient_apply,
        proposalEndpoint_shift, P.step n (by omega)]
      ring
  simpa [P.start,P.finish,shiftVertex] using tel P.length le_rfl

private theorem translated_path_energy [Fintype L] {T : Table G I L}
    (R : ReversibleProposalTable T) {i : I} {d : G} (P : ProposalTranslationPath T i d)
    (f : (G × I) →₀ ℝ) {Q : Type*} (x : Q ↪ G) :
    Summable (fun q => (f (x q,i)-f (x q+d,i))^2) ∧
      (∑' q, (f (x q,i)-f (x q+d,i))^2) ≤ (P.length:ℝ)^2*‖proposalGradient R f‖^2 := by
  let y := proposalGradient R f
  let atStep (j : ℕ) (q : Q) := (shiftVertex (x q) (P.atVertex j),P.label j)
  let sq (j : ℕ) (q : Q) := (y (atStep j q))^2
  let δ (q : Q) := (f (x q,i)-f (x q+d,i))^2
  have inj (j : ℕ) : Function.Injective (atStep j) := by
    intro v w h
    exact x.injective (add_right_cancel (congrArg (fun p : (G × I) × L => p.1.1) h))
  have sumY := dirichlet_sq_summable y
  have sumStep (j : ℕ) : Summable (sq j) := sumY.comp_injective (inj j)
  have est (q : Q) : δ q ≤ (P.length:ℝ)*∑ j ∈ Finset.range P.length, sq j q := by
    rw [show δ q = (∑ j ∈ Finset.range P.length, y (atStep j q))^2 by
      rw [translated_path_telescope R P f (x q)]]
    simpa [sq] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range P.length)
      (fun _ => (1:ℝ)) (fun j => y (atStep j q))
  have sumB : Summable (fun q => (P.length:ℝ)*∑ j ∈ Finset.range P.length, sq j q) :=
    (summable_sum (fun j _ => sumStep j)).mul_left _
  have sumδ : Summable δ := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) est sumB
  have stepBound (j : ℕ) : (∑' q, sq j q) ≤ ‖y‖^2 := by
    rw [dirichlet_norm_sq]
    exact (sumStep j).tsum_le_tsum_of_inj (atStep j) (inj j)
      (fun _ _ => sq_nonneg _) (fun _ => le_rfl) sumY
  refine ⟨sumδ, ?_⟩
  calc
    _ ≤ ∑' q, (P.length:ℝ)*∑ j ∈ Finset.range P.length, sq j q :=
      sumδ.tsum_le_tsum est sumB
    _ = (P.length:ℝ)*∑ j ∈ Finset.range P.length, ∑' q, sq j q := by
      rw [tsum_mul_left, Summable.tsum_finsetSum (fun j _ => sumStep j)]
    _ ≤ (P.length:ℝ)*∑ _ ∈ Finset.range P.length, ‖y‖^2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => stepBound j)) (Nat.cast_nonneg _)
    _ = _ := by simp [y,pow_two,mul_assoc]

/-- The positive unit displacement in coordinate `j` of a lattice cell. -/
def periodicUnit {d : ℕ} (j : Fin d) : Fin d → ℤ := Pi.single j 1

private def orthantCell {d : ℕ} (hd : 3 ≤ d) (u : Fin d → ℤ) (p : Triple) : Fin d → ℤ :=
  u + Pi.single (⟨0,by omega⟩ : Fin d) (p.1:ℤ) +
    Pi.single (⟨1,by omega⟩ : Fin d) (p.2.1:ℤ) +
    Pi.single (⟨2,by omega⟩ : Fin d) (p.2.2:ℤ)

private theorem orthantCell_injective {d : ℕ} (hd : 3 ≤ d) (u : Fin d → ℤ) :
    Function.Injective (orthantCell hd u) := by
  intro p q eq
  have eq₀ := congrFun eq (⟨0,by omega⟩ : Fin d)
  have eq₁ := congrFun eq (⟨1,by omega⟩ : Fin d)
  have eq₂ := congrFun eq (⟨2,by omega⟩ : Fin d)
  simp [orthantCell,Pi.single_apply,Fin.ext_iff] at eq₀ eq₁ eq₂
  exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

private theorem orthantCell_zero {d : ℕ} (hd : 3 ≤ d) (u : Fin d → ℤ) :
    orthantCell hd u (0,0,0) = u := by
  simp [orthantCell]

private theorem orthantCell_step_x {d : ℕ} (hd : 3 ≤ d) (u : Fin d → ℤ) (p : Triple) :
    orthantCell hd u (p.1+1,p.2) = orthantCell hd u p + periodicUnit (⟨0,by omega⟩ : Fin d) := by
  simp only [orthantCell,periodicUnit,Nat.cast_add,Nat.cast_one,Pi.single_add]
  abel

private theorem orthantCell_step_y {d : ℕ} (hd : 3 ≤ d) (u : Fin d → ℤ) (p : Triple) :
    orthantCell hd u (p.1,p.2.1+1,p.2.2) = orthantCell hd u p + periodicUnit (⟨1,by omega⟩ : Fin d) := by
  simp only [orthantCell,periodicUnit,Nat.cast_add,Nat.cast_one,Pi.single_add]
  abel

private theorem orthantCell_step_z {d : ℕ} (hd : 3 ≤ d) (u : Fin d → ℤ) (p : Triple) :
    orthantCell hd u (p.1,p.2.1,p.2.2+1) = orthantCell hd u p + periodicUnit (⟨2,by omega⟩ : Fin d) := by
  simp only [orthantCell,periodicUnit,Nat.cast_add,Nat.cast_one,Pi.single_add]
  abel

/-- Translated paths from each type to its unit translates transfer the
three-dimensional orthant estimate to the periodic lattice. The norm is
the full directed-edge energy norm on the periodic graph. -/
theorem periodicProposalEvaluation [Fintype I] [Fintype L] {d : ℕ} (hd : 3 ≤ d)
    {T : Table (Fin d → ℤ) I L} (R : ReversibleProposalTable T)
    (paths : ∀ (i : I) (j : Fin d), Nonempty (ProposalTranslationPath T i (periodicUnit j))) :
    ∃ C : ℝ, 0 ≤ C ∧ BoundedProposalEvaluation R C := by
  let P (i : I) (j : Fin d) := Classical.choice (paths i j)
  let M : ℕ := ∑ i : I, ∑ j : Fin d, (P i j).length
  refine ⟨rayConstant*M, mul_nonneg (by unfold rayConstant; positivity) (Nat.cast_nonneg _), ?_⟩
  intro f v
  rcases v with ⟨u,i⟩
  let x : Triple ↪ (Fin d → ℤ) := ⟨orthantCell hd u,orthantCell_injective hd u⟩
  let F (n j k : ℕ) := f (x (n,j,k),i)
  let H : ℝ := (M:ℝ)^2 * ‖proposalGradient R f‖^2
  have transfer (j : Fin d) :
      Summable (fun p => (f (x p,i)-f (x p+periodicUnit j,i))^2) ∧
        (∑' p, (f (x p,i)-f (x p+periodicUnit j,i))^2) ≤ H := by
    obtain ⟨hs,hb⟩ := translated_path_energy R (P i j) f x
    have length_le : (P i j).length ≤ M := by
      calc
        _ ≤ ∑ k : Fin d, (P i k).length :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        _ ≤ M := Finset.single_le_sum (f := fun v : I => ∑ k : Fin d, (P v k).length)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact ⟨hs, hb.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast length_le) 2) (sq_nonneg _))⟩
  have tx : ∀ p, dx F p = f (x p,i)-f (x p+periodicUnit (⟨0,by omega⟩ : Fin d),i) := by
    intro p
    dsimp only [F,dx,x,Function.Embedding.coeFn_mk]
    rw [orthantCell_step_x]
  have ty : ∀ p, dy F p = f (x p,i)-f (x p+periodicUnit (⟨1,by omega⟩ : Fin d),i) := by
    intro p
    dsimp only [F,dy,x,Function.Embedding.coeFn_mk]
    rw [orthantCell_step_y]
  have tz : ∀ p, dz F p = f (x p,i)-f (x p+periodicUnit (⟨2,by omega⟩ : Fin d),i) := by
    intro p
    dsimp only [F,dz,x,Function.Embedding.coeFn_mk]
    rw [orthantCell_step_z]
  have hx := transfer (⟨0,by omega⟩ : Fin d)
  have hy := transfer (⟨1,by omega⟩ : Fin d)
  have hz := transfer (⟨2,by omega⟩ : Fin d)
  let S : Set Triple := {p | (x p,i) ∈ f.support}
  have finiteS : S.Finite := f.support.finite_toSet.preimage
    (fun p _ q _ eq => x.injective (congrArg Prod.fst eq))
  let N := (finiteS.toFinset.sup Prod.fst)+1
  have vanishes (j k : ℕ) : F N j k = 0 := by
    apply Finsupp.not_mem_support_iff.1
    intro h
    have hm : (N,j,k) ∈ finiteS.toFinset := finiteS.mem_toFinset.mpr h
    have le : N ≤ finiteS.toFinset.sup Prod.fst := Finset.le_sup (f := Prod.fst) hm
    dsimp [N] at le
    omega
  have b := orthant_point_bound F N vanishes H
    (by simpa only [tx] using hx.1) (by simpa only [ty] using hy.1) (by simpa only [tz] using hz.1)
    (by simpa only [tx] using hx.2) (by simpa only [ty] using hy.2) (by simpa only [tz] using hz.2)
  have origin : F 0 0 0 = f (u,i) := by
    change f (orthantCell hd u (0,0,0),i) = f (u,i)
    rw [orthantCell_zero]
  rw [origin] at b
  simpa [H,Real.sqrt_mul (sq_nonneg (M:ℝ)),
    Real.sqrt_sq (Nat.cast_nonneg M), Real.sqrt_sq (norm_nonneg _),mul_assoc] using b

/-- Bounded finite-energy Green potentials for a periodic lattice with
coordinate translation paths. The dimension restriction in the manuscript
implies the three-coordinate condition used by the energy argument. -/
theorem periodicCellGreenPotential [Fintype I] [Fintype L] {d : ℕ} (hd : 3 ≤ d)
    {T : Table (Fin d → ℤ) I L} (R : ReversibleProposalTable T)
    (paths : ∀ (i : I) (j : Fin d), Nonempty (ProposalTranslationPath T i (periodicUnit j))) :
    ∃ B E : ℝ, 0 ≤ B ∧ 0 ≤ E ∧ ∀ u, Nonempty (CellGreenPotential T u B E) := by
  obtain ⟨C,C0,bound⟩ := periodicProposalEvaluation hd R paths
  exact ⟨(Fintype.card I : ℝ)*(2*C^2),(Fintype.card I : ℝ)^2*(4*C^2),
    by positivity, by positivity, cellGreenPotentialOfEvaluation R C C0 bound⟩

end Transfer

section StoppingStart

open MeasureTheory ProbabilityTheory Coupling TypeSynchronization Filter

/-- The marked-cell maximum estimate on a connected periodic lattice.
The Green potential is constructed from the table. The comparison
and splice estimates of Theorem 1.1 are not hypotheses here. -/
theorem lemma34AfterPeriodicProposalStop [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L]
    [MeasurableSingletonClass L] {d : ℕ} (hd : 3 ≤ d) {T : Table (Fin d → ℤ) I L}
    (rev : I × L ≃ I × L) (involutive : Function.Involutive rev)
    (reverseType : ∀ p : I × L, (rev p).1 = (move T p.1 p.2).2)
    (reverseMove : ∀ p : I × L, (move T (rev p).1 (rev p).2).1 = -(move T p.1 p.2).1)
    (connected : ProposalTableConnected T)
    (a : ℝ≥0∞) (ha : a ≤ 1) (half : 1/2 ≤ a.toReal) (A : ℝ) :
    ∀ᶠ h : ℕ in atTop, ∀ (z : (Fin d → ℤ) × I × Marks (Fin d → ℤ) I) (N : ℕ)
      (τ : (Fin N → Rows I L) → ℕ), ProposalStoppingRule τ →
      ∀ (w₀ : Fin N → Rows I L), τ w₀+(h+1) ≤ N →
        let S := stoppedProposalHistory τ ⁻¹' {stoppedProposalHistory τ w₀}
        iid (tickLaw I L a ha) N S ≠ 0 →
        (ProbabilityTheory.cond (iid (tickLaw I L a ha) N) S).real
          {w | ∃ u, (h:ℝ)^(0.6:ℝ) <
            (cellVisits (fun t => markedProposalCell T z w (τ w+t)) u (h+1) : ℝ)}
          ≤ (h:ℝ)^(-A) := by
  let R := reversibleProposalOfLabelReversal T rev involutive reverseType reverseMove
  obtain ⟨B,E,B0,E0,potentials⟩ := periodicCellGreenPotential hd R
    (fun i j => proposalTranslationPathOfConnected connected i (periodicUnit j))
  exact lemma34AfterMarkedProposalStop T a ha half B E A B0 E0 potentials

end StoppingStart

#print axioms vertexGreenPotentialOfEvaluation
#print axioms periodicProposalEvaluation
#print axioms periodicCellGreenPotential
#print axioms lemma34AfterPeriodicProposalStop

end ORRW.Theorem11.Occupation
