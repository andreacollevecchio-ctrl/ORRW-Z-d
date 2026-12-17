import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! Weak convergence on continuous half-line paths from integer restrictions.
The topology is mathlib's compact-open topology, not the topology of
pointwise convergence. No common probability space for the laws is required. -/
open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ORRW.HalfLine
noncomputable section

abbrev Time := Ici (0 : ℝ)
abbrev CompactTime (H : ℝ) := Icc (0 : ℝ) H
abbrev Path (E : Type*) [TopologicalSpace E] := C(Time, E)
abbrev CompactPath (E : Type*) [TopologicalSpace E] (H : ℝ) := C(CompactTime H, E)

local instance : LocallyCompactSpace Time := isClosed_Ici.locallyCompactSpace

variable {E : Type*} [MetricSpace E]

local instance : MeasurableSpace (Path E) := borel _
local instance : BorelSpace (Path E) := ⟨rfl⟩
local instance (H : ℝ) : MeasurableSpace (CompactPath E H) := borel _
local instance (H : ℝ) : BorelSpace (CompactPath E H) := ⟨rfl⟩

def incl (H : ℝ) : C(CompactTime H, Time) :=
  ⟨fun t => ⟨t.1, t.2.1⟩, continuous_subtype_val.subtype_mk _⟩

def restrict (H : ℝ) (p : Path E) : CompactPath E H := p.comp (incl H)

theorem continuous_restrict (H : ℝ) : Continuous (restrict (E := E) H) :=
  ContinuousMap.continuous_precomp (incl H)

def truncate (H J : ℝ) (h : H ≤ J) : C(CompactTime H, CompactTime J) :=
  ⟨fun t => ⟨t.1, t.2.1, t.2.2.trans h⟩, continuous_subtype_val.subtype_mk _⟩

theorem restrict_factor (H J : ℝ) (h : H ≤ J) (p : Path E) :
    restrict H p = (restrict J p).comp (truncate H J h) := by
  ext t
  rfl

def cap (H : ℝ) (hH : 0 ≤ H) : C(Time, CompactTime H) :=
  ⟨fun t => ⟨min t.1 H, le_min t.2 hH, min_le_right _ _⟩,
    (continuous_subtype_val.min continuous_const).subtype_mk _⟩

def extend (H : ℝ) (hH : 0 ≤ H) (p : CompactPath E H) : Path E :=
  p.comp (cap H hH)

theorem continuous_extend (H : ℝ) (hH : 0 ≤ H) :
    Continuous (extend (E := E) H hH) := ContinuousMap.continuous_precomp (cap H hH)

theorem extend_restrict_apply (H : ℝ) (hH : 0 ≤ H) (p : Path E)
    (t : Time) (ht : (t : ℝ) ≤ H) :
    extend H hH (restrict H p) t = p t := by
  change p ⟨min t.1 H, _⟩ = p t
  congr 1
  exact Subtype.ext (min_eq_left ht)

/-- Any compact set of nonnegative times lies in one positive integer horizon. -/
theorem compact_has_horizon (K : Set Time) (hK : IsCompact K) :
    ∃ H : ℕ, ∀ t ∈ K, (t : ℝ) ≤ (H + 1 : ℕ) := by
  obtain ⟨b, hb⟩ := (hK.image continuous_subtype_val).bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt b
  refine ⟨N, fun t ht => ?_⟩
  have ht' : (t : ℝ) ≤ b := hb ⟨t, ht, rfl⟩
  exact ht'.trans (hN.le.trans (by exact_mod_cast Nat.le_succ N))

/-- The actual path type carries locally uniform convergence, by the pinned
mathlib compact-open/compact-convergence equivalence. -/
theorem tendsto_path_iff_uniformOn_compacts {α : Type*} {l : Filter α}
    {f : α → Path E} {p : Path E} :
    Tendsto f l (𝓝 p) ↔ ∀ K : Set Time, IsCompact K →
      TendstoUniformlyOn (fun a t => f a t) p l K :=
  ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn

/-- Eventual exact agreement on every compact set implies compact-open convergence. -/
theorem tendsto_of_eventually_agree {α : Type*} {l : Filter α}
    {f : α → Path E} {p : Path E}
    (h : ∀ K : Set Time, IsCompact K → ∀ᶠ a in l, ∀ t ∈ K, f a t = p t) :
    Tendsto f l (𝓝 p) := by
  rw [ContinuousMap.tendsto_nhds_compactOpen]
  intro K hK U _ hp
  filter_upwards [h K hK] with a ha t ht
  rw [ha t ht]
  exact hp ht

theorem tendsto_extend_restrict (p : Path E) :
    Tendsto (fun H : ℕ => extend (H + 1 : ℕ) (Nat.cast_nonneg _) (restrict (H + 1 : ℕ) p))
      atTop (𝓝 p) := by
  apply tendsto_of_eventually_agree
  intro K hK
  obtain ⟨N, hN⟩ := compact_has_horizon K hK
  filter_upwards [eventually_ge_atTop N] with H hH t ht
  exact extend_restrict_apply _ _ _ _ ((hN t ht).trans (by exact_mod_cast Nat.succ_le_succ hH))

/-- Measurability of an actual continuous-path-valued function follows from
measurability of its compact restrictions. -/
theorem measurable_of_restrictions {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Path E}
    (h : ∀ H : ℕ, Measurable (restrict (H + 1 : ℕ) ∘ f)) : Measurable f := by
  have hm (H : ℕ) : Measurable (fun ω => extend (H + 1 : ℕ)
      (Nat.cast_nonneg _) (restrict (H + 1 : ℕ) (f ω))) :=
    (continuous_extend _ _).measurable.comp (h H)
  apply measurable_of_tendsto_metrizable hm
  exact tendsto_pi_nhds.2 (fun ω => tendsto_extend_restrict (f ω))

noncomputable def restrictLaw (H : ℝ) (μ : ProbabilityMeasure (Path E)) :
    ProbabilityMeasure (CompactPath E H) :=
  μ.map (continuous_restrict H).measurable.aemeasurable

/-- Closed cylinders surrounding F, one for each integer horizon. -/
def closedCylinder (F : Set (Path E)) (N : ℕ) : Set (Path E) :=
  restrict (N + 1 : ℕ) ⁻¹' closure (restrict (N + 1 : ℕ) '' F)

theorem isClosed_closedCylinder (F : Set (Path E)) (N : ℕ) :
    IsClosed (closedCylinder F N) := isClosed_closure.preimage (continuous_restrict _)

theorem subset_closedCylinder (F : Set (Path E)) (N : ℕ) : F ⊆ closedCylinder F N :=
  fun p hp => subset_closure ⟨p, hp, rfl⟩

theorem closedCylinder_antitone (F : Set (Path E)) : Antitone (closedCylinder F) := by
  intro i j hij p hp
  let h : ((i + 1 : ℕ) : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ hij
  let r : CompactPath E (j + 1 : ℕ) → CompactPath E (i + 1 : ℕ) :=
    fun q => q.comp (truncate _ _ h)
  have hr : Continuous r := ContinuousMap.continuous_precomp _
  have hsub : restrict (j + 1 : ℕ) '' F ⊆ r ⁻¹' closure (restrict (i + 1 : ℕ) '' F) := by
    rintro _ ⟨q, hq, rfl⟩
    apply subset_closure
    exact ⟨q, hq, restrict_factor _ _ h q⟩
  have hh := closure_minimal hsub (isClosed_closure.preimage hr)
  have hp' := hh hp
  change r (restrict (j + 1 : ℕ) p) ∈ closure (restrict (i + 1 : ℕ) '' F) at hp'
  change restrict (i + 1 : ℕ) p ∈ closure (restrict (i + 1 : ℕ) '' F)
  rw [restrict_factor _ _ h p]
  exact hp'

/-- The decreasing closed cylinders recover every closed set exactly. -/
theorem iInter_closedCylinder (F : Set (Path E)) (hF : IsClosed F) :
    (⋂ N : ℕ, closedCylinder F N) = F := by
  classical
  apply Subset.antisymm
  · intro p hp
    rw [← hF.closure_eq]
    apply mem_closure_iff_nhds.2
    intro V hV
    obtain ⟨S, hS, hSU, hSV⟩ := (ContinuousMap.mem_nhds_iff).1 hV
    let K : Set Time := ⋃ ku ∈ S, ku.1
    have hK : IsCompact K := hS.isCompact_biUnion (fun ku hku => (hSU ku.1 ku.2 hku).1)
    obtain ⟨N, hN⟩ := compact_has_horizon K hK
    let H : ℝ := (N + 1 : ℕ)
    let W : Set (CompactPath E H) :=
      {q | ∀ ku ∈ S, MapsTo (extend H (Nat.cast_nonneg _) q) ku.1 ku.2}
    have hW : IsOpen W := by
      have heq : W = ⋂ ku ∈ S,
          (extend (E := E) H (Nat.cast_nonneg _)) ⁻¹' {g | MapsTo g ku.1 ku.2} := by
        ext q; simp [W]
      rw [heq]
      exact hS.isOpen_biInter (fun ku hku =>
        (ContinuousMap.isOpen_setOf_mapsTo (hSU ku.1 ku.2 hku).1
          (hSU ku.1 ku.2 hku).2.1).preimage (continuous_extend _ _))
    have hpW : restrict H p ∈ W := by
      intro ku hku t ht
      have htK : t ∈ K := mem_iUnion.2 ⟨ku, mem_iUnion.2 ⟨hku, ht⟩⟩
      rw [extend_restrict_apply _ _ _ _ (hN t htK)]
      exact (hSU ku.1 ku.2 hku).2.2 ht
    have hpcl : restrict H p ∈ closure (restrict H '' F) := mem_iInter.1 hp N
    obtain ⟨q, hqW, hqF⟩ := (mem_closure_iff_nhds.1 hpcl) W (hW.mem_nhds hpW)
    obtain ⟨g, hgF, rfl⟩ := hqF
    refine ⟨g, hSV ?_, hgF⟩
    intro A U hAU t ht
    have htK : t ∈ K := mem_iUnion.2 ⟨(A,U), mem_iUnion.2 ⟨hAU, ht⟩⟩
    have hh := hqW (A,U) hAU ht
    rw [extend_restrict_apply _ _ _ _ (hN t htK)] at hh
    exact hh
  · intro p hp
    exact mem_iInter.2 (fun N => subset_closedCylinder F N hp)

/-- Portmanteau on compact-open paths: convergence on all positive integer
horizons to the restrictions of a single given law implies weak convergence
on the half-line. -/
theorem tendsto_of_restriction_laws (μn : ℕ → ProbabilityMeasure (Path E))
    (μ : ProbabilityMeasure (Path E))
    (h : ∀ N : ℕ, Tendsto (fun n => restrictLaw (N + 1 : ℕ) (μn n))
      atTop (𝓝 (restrictLaw (N + 1 : ℕ) μ))) :
    Tendsto μn atTop (𝓝 μ) := by
  have hclosed : ∀ F : Set (Path E), IsClosed F →
      limsup (fun n => (μn n : Measure _) F) atTop ≤ (μ : Measure _) F := by
    intro F hF
    have hbound (N : ℕ) :
        limsup (fun n => (μn n : Measure _) F) atTop ≤ (μ : Measure _) (closedCylinder F N) := by
      let H : ℝ := (N + 1 : ℕ)
      let A : Set (CompactPath E H) := closure (restrict H '' F)
      have hc : IsClosed A := isClosed_closure
      have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (h N) hc
      have hm (p : ProbabilityMeasure (Path E)) :
          (restrictLaw H p : Measure _) A = (p : Measure _) (closedCylinder F N) :=
        p.map_apply' (continuous_restrict H).measurable.aemeasurable hc.measurableSet
      change limsup (fun n => (restrictLaw H (μn n) : Measure _) A) atTop ≤
        (restrictLaw H μ : Measure _) A at hlim
      simp_rw [hm] at hlim
      refine le_trans (limsup_le_limsup ?_) hlim
      exact Eventually.of_forall (fun n => measure_mono (subset_closedCylinder F N))
    calc
      _ ≤ ⨅ N, (μ : Measure _) (closedCylinder F N) := le_iInf hbound
      _ = (μ : Measure _) (⋂ N, closedCylinder F N) :=
        ((closedCylinder_antitone F).measure_iInter
          (fun N => (isClosed_closedCylinder F N).measurableSet.nullMeasurableSet)
          ⟨0, measure_ne_top _ _⟩).symm
      _ = (μ : Measure _) F := by rw [iInter_closedCylinder F hF]
  exact tendsto_of_forall_isOpen_le_liminf (fun G hG => by
    apply ENNReal.coe_le_coe.mp
    have hopen := (limsup_measure_closed_le_iff_liminf_measure_open_ge.1 hclosed) G hG
    have hmap :
        ENNReal.ofNNReal (liminf (fun n => μn n G) atTop) =
          liminf (ENNReal.ofNNReal ∘ fun n => μn n G) atTop :=
      Monotone.map_liminf_of_continuousAt (F := atTop) ENNReal.coe_mono
        (fun n => μn n G) ENNReal.continuous_coe.continuousAt
        (IsBoundedUnder.isCoboundedUnder_ge ⟨1, by simp⟩) ⟨0, by simp⟩
    rw [hmap]
    change ((μ G : ℝ≥0) : ℝ≥0∞) ≤ liminf (fun n => (((μn n) G : ℝ≥0) : ℝ≥0∞)) atTop
    simpa only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using hopen)

end

end ORRW.HalfLine
