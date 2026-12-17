import JumpVarianceLimit
import ClippedJumpClock
import GaussianComparison

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Classical Topology
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.JumpClockTimeChange ORRW.ClippedJumpClock ORRW.Theorem11.Coupling
variable {d : ℕ} [NeZero d]

abbrev JumpPath (d : ℕ) := C(Interval 1, Fin d → ℝ)
local instance : MeasurableSpace (JumpPath d) := borel _
local instance : BorelSpace (JumpPath d) := ⟨rfl⟩

def timeOne : Interval 1 := ⟨1,by norm_num,le_rfl⟩
def endpoint (p : JumpPath d) := p timeOne
omit [NeZero d] in
theorem continuous_endpoint : Continuous (endpoint (d := d)) := continuous_eval_const _

noncomputable def jumpPolygonLaw (a : ℝ≥0∞) (ha : a≤1) (n : ℕ) : ProbabilityMeasure (JumpPath d) :=
  lawOf (law d a ha) (measurable_polygon (fun k => measurable_W (d := d) k) 1 n)

omit [NeZero d] in
theorem endpoint_polygon (n : ℕ) (ω : Stream d) :
    endpoint (polygon 1 (scale n) n (fun k => W d k ω)) = scale n • W d n ω := by
  change scale n • interp (gridSize 1 n) (fun k => W d k ω) ((n:ℝ)*1) = _
  rw [mul_one,interp_eval _ _ (Nat.cast_nonneg _) (by simp [gridSize])]
  simp

/-- Evaluation at time one of the same compact-interval polygons as the clock theorem. -/
theorem endpoint_coord_limit (a : ℝ≥0∞) (ha : a≤1) (l : Fin d) (Λ : ProbabilityMeasure (JumpPath d))
    (weak : Tendsto (jumpPolygonLaw (d := d) a ha) atTop (𝓝 Λ)) :
    let e : JumpPath d → ℝ := fun p => endpoint p l
    let c : Continuous e := (continuous_apply l).comp continuous_endpoint
    Tendsto (fun n => lawOf (law d a ha) (measurable_scaledJumpCoord l n)) atTop
      (𝓝 (Λ.map c.measurable.aemeasurable)) := by
  intro e c
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ weak c
  apply h.congr
  intro n
  unfold jumpPolygonLaw
  rw [map_lawOf _ _ c]
  apply Subtype.ext
  change (law d a ha).map (e ∘ _) = (law d a ha).map _
  apply congrArg (fun f : Stream d → ℝ => (law d a ha).map f)
  funext ω
  change endpoint (polygon 1 (scale n) n (fun k => W d k ω)) l = _
  rw [endpoint_polygon]
  simp [Pi.smul_apply,smul_eq_mul,scale,scaledJumpCoord,div_eq_inv_mul]

/-- For a Gaussian time-one coordinate of the functional limit, its variance
is the coefficient appearing in the finite-time second-moment error. -/
theorem gaussian_path_variance_rate (l : Fin d) (K H : ℝ) (hK : 0≤K) (hH : 0≤H) :
    ∃ (a₀ : ℝ≥0∞) (D : ℝ), 2⁻¹≤a₀ ∧ a₀<1 ∧ 0≤D ∧
      ∀ (a : ℝ≥0∞) (ha : a≤1), a₀≤a → DirectJumpTail a ha l K H →
      ∀ (Λ : ProbabilityMeasure (JumpPath d)), Tendsto (jumpPolygonLaw a ha) atTop (𝓝 Λ) →
      ∀ v : ℝ≥0, (Λ : Measure (JumpPath d)).map (fun p => endpoint p l) = gaussianReal 0 v →
        0.9/(d:ℝ)≤(v:ℝ) ∧ (v:ℝ)≤1.1/d ∧ (a=1 → (v:ℝ)=1/d) ∧
          ∀ (n : ℕ) (k : Fin d), 1≤n → |variance d a ha n k-n*(v:ℝ)|≤D*(n:ℝ)^(0.56:ℝ) := by
  obtain ⟨a₀,D,h0,h1,D0,win⟩ := variance_window_of_directJumpTail l K H hK hH
  refine ⟨a₀,D,h0,h1,D0,?_⟩
  intro a ha low tail Λ weak v gauss
  obtain ⟨q,hl,hr,one,rate⟩ := win a ha low tail
  have ap : 0<a := lt_of_lt_of_le (by norm_num : (0:ℝ≥0∞)<2⁻¹) (h0.trans low)
  let c : Continuous (fun p : JumpPath d => endpoint p l) := (continuous_apply l).comp continuous_endpoint
  let ν := Λ.map c.measurable.aemeasurable
  have lawid : (ν : Measure ℝ).map id = gaussianReal 0 v := by rw [Measure.map_id]; exact gauss
  have int2 : Integrable (fun x : ℝ => x^2) (ν : Measure ℝ) := by
    simpa [sq_abs] using (gaussianAbsMoment _ id lawid 2).1
  have eq := variance_coefficient_of_endpoint_limit a ha ap l K H hK hH tail q D
    (fun n hn => rate n l hn) ν int2 (endpoint_coord_limit a ha l Λ weak)
  have qv : q=(v:ℝ) := eq.trans (gaussianMoments _ id lawid).2
  simpa only [qv] using And.intro hl (And.intro hr (And.intro one rate))

#print axioms endpoint_polygon
#print axioms endpoint_coord_limit
#print axioms gaussian_path_variance_rate
end ORRW.FreshLatticeSymmetry.NN
