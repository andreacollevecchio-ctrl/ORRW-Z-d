import CatalogueAnnulus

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

/-- The filtered child's start index depends on the prefix, but its position
and failing test coincide with the original start and test. -/
theorem coarse_bad {J : ℝ} (hj : 0 ≤ J) (step : ∀ row z, dist (tick T row z).1 z.1 ≤ J)
    (w : Word) (s b h k : ℕ) (x : Cell d) (z : St (Cell d) I)
    (sr : s ≤ R) (move : (h:ℝ)*J ≤ s) (ends : b+h=k+1) (last : k ≤ endpoint P w)
    (idx : (through P w k)[b]? = some z) (parent : dist z.1 c ≤ 2*R) (near : dist z.1 x < s)
    (bad : FailsAt (f.tests s c) (through P w k) (f.tests s c).S.p b h) :
    let V := f.tests s x
    let recd := childTrace (Metric.closedBall x (4*(s:ℝ))) (through P w (endpoint P w))
    ∃ j, j+h ≤ recd.length ∧ recd[j]? = some z ∧ StartIn V recd j ∧ FailsAt V recd V.S.p j h := by
  intro V recd
  have bh : b ≤ k := by have := failsAt_pos _ _ bad; omega
  have cell : absoluteCell P w b = z.1 := congrArg Prod.fst
    (Option.some.inj ((through_get P w bh).symm.trans idx))
  have close := band_displacement P w s h b k J hj step sr move ends (by rw [cell]; exact parent)
  let l := through P w k
  let full := through P w (endpoint P w)
  let D := Metric.closedBall x (4*(s:ℝ))
  let p := l.take b
  let q := l.drop b
  have len : l.length = k+1 := through_length P w k
  have lp : p.length = b := by simp only [p,List.length_take,len]; omega
  have lq : q.length = h := by simp only [q,List.length_drop,len]; omega
  have split : p++q = through P w k := List.take_append_drop ..
  have total : p++q++full.drop (k+1) = full := by
    rw [split,← through_take P w last]
    exact List.take_append_drop ..
  have radius (u) (hu : u ∈ q) : dist u.1 x ≤ 2*s := by
    have le := close u hu
    rw [cell] at le
    linarith only [dist_triangle u.1 z.1 x,le,near]
  have inside : ∀ u ∈ q, u.1 ∈ D := fun u hu =>
    Metric.mem_closedBall.mpr (by linarith [radius u hu,Nat.cast_nonneg (α:=ℝ) s])
  have interior : ∀ u ∈ q, Metric.ball u.1 (V.rho*V.S.R) ⊆ D := by
    intro u hu y hy
    change dist y u.1 < (1/100:ℝ)*s at hy
    apply Metric.mem_closedBall.mpr
    linarith only [dist_triangle y u.1 x,hy,radius u hu,Nat.cast_nonneg (α:=ℝ) s]
  have transferred := transfer_bad_window V D p q (full.drop (k+1)) z h lq inside interior
    (by rw [split,lp]; exact idx) (by rw [split,lp]; exact bad)
  rw [total] at transferred
  exact ⟨_,transferred.1,transferred.2.1,⟨z,transferred.2.1,Metric.mem_ball.mpr near⟩,transferred.2.2⟩

theorem band_count (s : ℕ) (s2 : 2 ≤ s) (sr : s ≤ R) (w : Word) (a : f.g.Tag)
    (V : Finset (Cell d)) (E : Cell d → Finset (Cell d)) (size : V.card ≤ f.g.balls)
    (pass : ∀ x ∈ V, f.CoarsePass P s w x (E x))
    (lat : TableInLattice T f.e)
    (cover : ∀ y ∈ f.lattice, (f.frame R a).band c (4*f.g.δ) y →
        dist y c ≤ 2*R ∧ ∃ x ∈ V, dist y x < s)
    (k : ℕ) (last : k ≤ endpoint P w) :
    (((through P w k).filter (fun z => (f.frame R a).band c (4*f.g.δ) z.1)).length:ℝ) ≤
      f.bandCost*(R:ℝ)^2*Real.log R := by
  let full := through P w (endpoint P w)
  let p := fun z : St (Cell d) I => (f.frame R a).band c (4*f.g.δ) z.1
  let q := fun (x : Cell d) (z : St (Cell d) I) => z.1 ∈ Metric.ball x s
  have incl : ∀ z ∈ full, p z → ∃ x ∈ V, q x z := by
    intro z hz band
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hz
    have le : j ≤ endpoint P w := by rw [through_length] at hj; omega
    have same := Option.some.inj ((through_get P w le).symm.trans
      ((List.getElem?_eq_getElem hj).trans (congrArg some eq)))
    have hzlat : z.1 ∈ f.lattice := by
      rw [← same]
      exact absoluteCell_lattice P (f.frame R a) f.e lat (fun _ h => h) w j
    exact (cover z.1 hzlat band).2
  have visits : (full.filter (fun z => p z)).length ≤ f.g.balls * visitCap f.Cv s := by
    apply (count_union V full p q incl).trans
    apply (Finset.sum_le_sum (g:=fun _ => visitCap f.Cv s) (fun x hx => (pass x hx).1)).trans
    simpa using Nat.mul_le_mul_right (visitCap f.Cv s) size
  have sublist : (through P w k).Sublist full := by
    rw [← through_take P w last]
    exact List.take_sublist _ _
  have nat := ((List.Sublist.filter (fun z => decide (p z)) sublist).length_le).trans visits
  have log : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have rs : (s:ℝ) ≤ R := by exact_mod_cast sr
  have cv := f.cv
  have cap : (visitCap f.Cv s:ℝ) ≤ (R:ℝ)^2*((f.Cv+1)*Real.log R) := by
    apply (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)).trans
    apply (visitCap_add_one_le_excursion_budget f.cv s2).trans
    have lg := Real.log_nonneg log
    gcongr
  have cast := (Nat.cast_le (α:=ℝ)).mpr nat
  rw [Nat.cast_mul] at cast
  refine cast.trans ((mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg _)).trans ?_)
  unfold bandCost
  exact le_of_eq (by ring)

/-- Deterministic annulus selection outside the actual coarse flag trigger.
The final flag record includes the endpoint, while both band tests stop strictly before it. -/
theorem valid_band {J : ℝ} (sc : f.Scales R J) (hj : 0 ≤ J)
    (step : ∀ row z, dist (tick T row z).1 z.1 ≤ J)
    (U : Finset (Cell d)) (enum : f.Enumerates R c U) (lat : TableInLattice T f.e)
    (w : Word) (no : ¬ f.CoarseHit P w) : ∃ a, f.BandOK P a w := by
  obtain ⟨a,V,E,sz,pass,cover,clear⟩ := f.annulus_net P sc U enum w no
  let s := R/f.g.Q
  let F := f.frame R a
  have sr : s ≤ R := Nat.div_le_self ..
  have start (k b : ℕ) (z : St (Cell d) I) (idx : (through P w k)[b]? = some z)
      (band : F.band c (4*f.g.δ) z.1) : dist z.1 c ≤ 2*R ∧ ∃ x ∈ V, dist z.1 x < s := by
    have bk : b ≤ k := by
      obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.mp idx
      rw [through_length] at h
      omega
    have eq := Option.some.inj ((through_get P w bk).symm.trans idx)
    apply cover z.1 _ band
    rw [← eq]
    exact absoluteCell_lattice P F f.e lat (fun _ h => h) w b
  refine ⟨a,?_⟩
  intro k hk recd
  refine ⟨?_,?_,f.band_count P s sc.sp sr w a V E sz pass lat cover k hk.le⟩
  · rintro ⟨b,ends,z,idx,band,bad⟩
    obtain ⟨parent,x,hx,near⟩ := start k b z idx band
    rw [through_length] at ends
    obtain ⟨j,le,_,st,fail⟩ := f.coarse_bad P hj step w s b _ k x z sr sc.movement ends hk.le
      idx parent near bad
    exact (pass x hx).2.1 ⟨j,le,st,fail⟩
  · rintro ⟨b,ends,z,idx,band,bad⟩
    have wide : F.band c (4*f.g.δ) z.1 := by
      exact band.trans (mul_le_mul_of_nonneg_right
        (show 5*f.g.ξ ≤ 4*f.g.δ by linarith [f.g.xi_le,f.g.pos]) (Nat.cast_nonneg R))
    obtain ⟨parent,x,hx,near⟩ := start k b z idx wide
    rw [through_length] at ends
    obtain ⟨j,le,index,st,fail⟩ := f.coarse_bad P hj step w s b _ k x z sr sc.fast ends hk.le
      idx parent near bad
    obtain ⟨u,iu,y,hy,ball⟩ := (pass x hx).2.2.2 j ⟨le,st,fail⟩
    have eq := Option.some.inj (iu.symm.trans index)
    rw [eq] at ball
    exact clear z.1 band x hx y hy ball

end Family
end ORRW.Theorem11.Coupling.OuterEntrance

