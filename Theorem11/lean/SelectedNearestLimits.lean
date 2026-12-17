import SelectedPeriodicLimits
import NearestGenuineHalfLine

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Classical Topology Matrix
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.JumpClockTimeChange ORRW.ClippedJumpClock ORRW.BrownianCovarianceContinuity
open ORRW.Theorem11.Coupling ORRW.Theorem11.ProposalArrays ORRW.Theorem11.PathMaximum ORRW.Theorem11.JumpClock
variable {d : ℕ} [NeZero d]
local instance (H : ℝ) : MeasurableSpace C(Interval H, Fin d → ℝ) := borel _
local instance (H : ℝ) : BorelSpace C(Interval H, Fin d → ℝ) := ⟨rfl⟩

open private clock_polygon_on from NearestCompactClockAssembly
local instance : MeasurableSpace (HalfLine.Path (Fin d → ℝ)) := borel _
local instance : BorelSpace (HalfLine.Path (Fin d → ℝ)) := ⟨rfl⟩

/-- The single type identifies the root for every direction geometry. -/
def nearestSelectedChild (d : ℕ) [NeZero d] : Prop :=
    let Γ := directionGraph (cellEmbedding d) (cellEmbedding_injective d)
    letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
    SelectedChild Γ.table ()

theorem nearest_green_clock_variance_of_selected_child (hd : 4≤d) :
    let Γ := directionGraph (cellEmbedding d) (cellEmbedding_injective d)
    letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
    SelectedChild Γ.table () →
    ∃ (a₀ : ℝ≥0∞) (K D : ℝ), 2⁻¹≤a₀ ∧ a₀<1 ∧ 0<K ∧ 0≤D ∧ ∀ a (ha : a≤1), a₀≤a →
      let ν := tickLaw Unit (Fin (2*Γ.Δ)) a ha
      let μ := Measure.infinitePi (fun _ : ℕ => ν)
      (∀ (v : Cell d × Unit) (H : Marks (Cell d) Unit) x,
        (∑' m, μ {ω | (markedJumpVertex Γ.table v H ω m).1=x}) ≤
          ENNReal.ofReal ((a.toReal^H.card)⁻¹*K/(1+‖x-v.1‖)^2)) ∧
      (∀ v H, ∀ᵐ ω ∂μ, ∀ z, {m | markedJumpVertex Γ.table v H ω m=z}.Finite) ∧
      ∃ q θ : ℝ, 0<θ ∧ θ≤1 ∧ CommonJumpRate Γ.table ν (θ/2) ∧
        CommonJumpRate (latticeTable d) (tickLaw Unit (Dir d) a ha) θ ∧
        0.9/d≤q ∧ q≤1.1/d ∧ (a=1 → q=1/(d:ℝ)) ∧
        (∀ (n : ℕ) (i : Fin d), 1≤n → |variance d a ha n i-n*q|≤D*(n:ℝ)^(0.56:ℝ)) ∧
        ∀ (H : ℝ) (hH : 0<H) (hθ : 0<θ) (fit : 1/θ<H) (V : Matrix (Fin d) (Fin d) ℝ),
          V.PosSemidef → Tendsto (signedProposalPolygonLaw a ha H) atTop (𝓝 (jumpBrownianLaw H hH V)) →
          Tendsto (jumpPolygonLaw a ha) atTop (𝓝 (clockBrownianLaw H θ hH hθ fit.le V)) ∧ θ⁻¹ • V=q • 1 := by
  intro Γ
  letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
  intro near
  obtain ⟨geom⟩ := direction_clock_geometry (cellEmbedding d) (cellEmbedding_injective d)
  obtain ⟨W,inv,Cv,Kc,R0,hCv,hKc,C,K,p,hC,hK,half,lt,go⟩ :=
    selected_all_horizons Γ geom hd (direction_graph_lattice d) near
  obtain ⟨v,D,_,hv,D0,var⟩ := nearest_variance_identifies_clock_covariance W inv C Cv Kc hC.le
    (by linarith) (by linarith) R0
  obtain ⟨w,_,hw,rate⟩ := signed_clock_of_periodic W inv C Cv Kc hC.le (by linarith) (by linarith) R0
  refine ⟨max p (max v w),K,D,half.trans (le_max_left ..),max_lt lt (max_lt hv hw),hK,D0,?_⟩
  intro a ha weak ν μ
  have second := (le_max_right ..).trans weak
  obtain ⟨all,child,green,transient⟩ := go a ha ((le_max_left ..).trans weak)
  obtain ⟨t,t0,hi,padded,signed⟩ := rate a ha ((le_max_right ..).trans second) (fun n => (all n).2.1) child
  obtain ⟨q,l,h,one,err,conv⟩ := var a ha ((le_max_left ..).trans second) (fun n => (all n).2.1) child
  refine ⟨green,transient,q,2*t,by positivity,by linarith,?_,signed,l,h,one,err,?_⟩
  · rwa [show 2*t/2=t by ring]
  · intro H hH hθ fit V psd
    exact conv H (2*t) hH hθ fit V psd (signed.2.mono fun _ x => (x ()).1)

theorem nearest_compact_conclusions_of_selected_child (hd : 4≤d) :
    let Γ := directionGraph (cellEmbedding d) (cellEmbedding_injective d)
    letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
    SelectedChild Γ.table () →
    ∃ (a₀ : ℝ≥0∞) (K D : ℝ), 2⁻¹≤a₀ ∧ a₀<1 ∧ 0<K ∧ 0≤D ∧ ∀ a (ha : a≤1), a₀≤a →
      let ν := tickLaw Unit (Fin (2*Γ.Δ)) a ha
      let μ := Measure.infinitePi (fun _ : ℕ => ν)
      (∀ (v : Cell d × Unit) (H : Marks (Cell d) Unit) x,
        (∑' m, μ {ω | (markedJumpVertex Γ.table v H ω m).1=x}) ≤
          ENNReal.ofReal ((a.toReal^H.card)⁻¹*K/(1+‖x-v.1‖)^2)) ∧
      (∀ v H, ∀ᵐ ω ∂μ, ∀ z, {m | markedJumpVertex Γ.table v H ω m=z}.Finite) ∧
      ∃ q θ : ℝ, 0<θ ∧ θ≤1 ∧ CommonJumpRate Γ.table ν (θ/2) ∧
        CommonJumpRate (latticeTable d) (tickLaw Unit (Dir d) a ha) θ ∧
        0.9/d≤q ∧ q≤1.1/d ∧ (a=1 → q=1/(d:ℝ)) ∧
        (∀ (n : ℕ) (i : Fin d), 1≤n → |variance d a ha n i-n*q|≤D*(n:ℝ)^(0.56:ℝ)) ∧
        ∀ (T H : ℝ) (hT : 0<T) (hH : 0<H), max 1 T / θ < H →
          ∀ V : Matrix (Fin d) (Fin d) ℝ, V.PosSemidef →
          Tendsto (signedProposalPolygonLaw a ha H) atTop (𝓝 (jumpBrownianLaw H hH V)) →
          θ⁻¹ • V=q • 1 ∧ Tendsto (signedJumpPolygonLawOn (d := d) a ha T) atTop
            (𝓝 (linearBrownianLaw T hT (Real.sqrt q • 1))) := by
  intro Γ
  letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
  intro near
  obtain ⟨a₀,K,D,half,lt,K0,D0,go⟩ := nearest_green_clock_variance_of_selected_child hd near
  refine ⟨a₀,K,D,half,lt,K0,D0,?_⟩
  intro a ha low ν μ
  obtain ⟨green,transient,q,θ,pos,hi,padded,signed,l,h,one,err,id⟩ := go a ha low
  refine ⟨green,transient,q,θ,pos,hi,padded,signed,l,h,one,err,?_⟩
  intro T H hT hH fit V psd ticks
  have fits := (div_le_div_of_nonneg_right (le_max_left (1:ℝ) T) pos.le).trans_lt fit
  have fitT := (div_le_div_of_nonneg_right (le_max_right (1:ℝ) T) pos.le).trans_lt fit
  have eq := (id H hH pos fits V psd ticks).2
  have all := compact_jump_limit_of_common_rate (latticeTable d) () latticeEmbedding (fun _ => 0)
    (tickLaw Unit (Dir d) a ha) θ signed T H hT fitT V psd ticks
  have q0 : 0≤q := le_trans (by positivity) l
  refine ⟨eq,?_⟩
  have normalized := all.congr (clock_polygon_on a ha T)
  simpa only [eq,jumpBrownianLaw,scalar_brownian_root q q0] using normalized

theorem nearest_scalar_variance_and_compact_limits_of_selected_child (hd : 4≤d) (child : nearestSelectedChild d) :
    let Γ := directionGraph (cellEmbedding d) (cellEmbedding_injective d)
    letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
    ∃ (a₀ : ℝ≥0∞) (K D : ℝ), 2⁻¹≤a₀ ∧ a₀<1 ∧ 0<K ∧ 0≤D ∧ ∀ a (ha : a≤1), a₀≤a →
      let ν := tickLaw Unit (Fin (2*Γ.Δ)) a ha
      let μ := Measure.infinitePi (fun _ : ℕ => ν)
      (∀ (v : Cell d × Unit) (H : Marks (Cell d) Unit) x,
        (∑' m, μ {ω | (markedJumpVertex Γ.table v H ω m).1=x}) ≤
          ENNReal.ofReal ((a.toReal^H.card)⁻¹*K/(1+‖x-v.1‖)^2)) ∧
      (∀ v H, ∀ᵐ ω ∂μ, ∀ z, {m | markedJumpVertex Γ.table v H ω m=z}.Finite) ∧
      ∃ q θ : ℝ, 0<θ ∧ θ≤1 ∧ CommonJumpRate Γ.table ν (θ/2) ∧
        CommonJumpRate (latticeTable d) (tickLaw Unit (Dir d) a ha) θ ∧
        0.9/d≤q ∧ q≤1.1/d ∧ (a=1 → q=1/(d:ℝ)) ∧
        (∀ (n : ℕ) (i : Fin d), 1≤n → |variance d a ha n i-n*q|≤D*(n:ℝ)^(0.56:ℝ)) ∧
        ∃ V : Matrix (Fin d) (Fin d) ℝ, V.PosDef ∧
          (θ/2)⁻¹ • V = q • 1 ∧ θ⁻¹ • ((2:ℝ) • V) = q • 1 ∧
          ∀ (H : ℝ) (hH : 0<H),
            Tendsto (proposalPolygonLaw Γ.table () ν H) atTop (𝓝 (jumpBrownianLaw H hH V)) ∧
            Tendsto (signedProposalPolygonLaw a ha H) atTop (𝓝 (jumpBrownianLaw H hH ((2:ℝ) • V))) ∧
            Tendsto (genuineCellPolygonLaw Γ.table () ν H) atTop (𝓝 (linearBrownianLaw H hH (Real.sqrt q • 1))) ∧
            Tendsto (signedJumpPolygonLawOn (d := d) a ha H) atTop (𝓝 (linearBrownianLaw H hH (Real.sqrt q • 1))) := by
  intro Γ
  letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
  obtain ⟨p,K,D,half,ltK,K0,D0,nn⟩ := nearest_compact_conclusions_of_selected_child hd child
  obtain ⟨geom⟩ := direction_clock_geometry (cellEmbedding d) (cellEmbedding_injective d)
  obtain ⟨u,_,_,ltU,_,per⟩ := periodic_green_and_compact_limits_of_selected_child Γ geom hd
    (direction_graph_connected d) (direction_graph_lattice d)
    (direction_graph_undirected (cellEmbedding d) (cellEmbedding_injective d)) child
  refine ⟨max p u,K,D,half.trans (le_max_left ..),max_lt ltK ltU,K0,D0,?_⟩
  intro a ha low ν μ
  obtain ⟨green,transient,q,θ,θ0,θ1,pclk,sclk,lo,hi,one,err,identify⟩ :=
    nn a ha ((le_max_left ..).trans low)
  obtain ⟨_,_,V,θp,pd,rate,_,lim⟩ := per a ha ((le_max_right ..).trans low)
  obtain ⟨ω,h1,h2⟩ := (rate.2.and pclk.2).exists
  have sameRate : θp=θ/2 := tendsto_nhds_unique ((h1 ()).1) ((h2 ()).1)
  have ticks := signed_proposal_limit_of_periodic a ha V pd.posSemidef (fun H hH => (lim () H hH).1)
  have scalePSD : ((2:ℝ) • V).PosSemidef := by
    rw [show (2:ℝ) • V = V+V by rw [← two_smul ℝ V]]
    exact pd.posSemidef.add pd.posSemidef
  have scalar (H : ℝ) (hH : 0<H) : θ⁻¹ • ((2:ℝ) • V) = q • 1 ∧
      Tendsto (signedJumpPolygonLawOn (d := d) a ha H) atTop (𝓝 (linearBrownianLaw H hH (Real.sqrt q • 1))) := by
    let J := max 1 H / θ + 1
    have fit : max 1 H / θ < J := lt_add_of_pos_right _ zero_lt_one
    have hJ : 0<J := (div_pos (lt_max_of_lt_left zero_lt_one) θ0).trans fit
    exact identify H J hH hJ fit _ scalePSD (ticks J hJ)
  have signedEq := (scalar 1 zero_lt_one).1
  have paddedEq : (θ/2)⁻¹ • V = q • 1 := by
    rw [← signedEq,smul_smul,inv_div,mul_comm,div_eq_mul_inv]
  refine ⟨green,transient,q,θ,θ0,θ1,pclk,sclk,lo,hi,one,err,V,pd,paddedEq,signedEq,?_⟩
  intro H hH
  obtain ⟨prop,jump⟩ := lim () H hH
  have q0 : 0≤q := le_trans (by positivity) lo
  rw [sameRate,paddedEq,jumpBrownianLaw,scalar_brownian_root q q0] at jump
  exact ⟨prop,ticks H hH,jump,(scalar H hH).2⟩

/-- Both half-line laws and the uniform moment estimate from one choice of coordinates. -/
theorem nearest_green_and_genuine_halfLine_of_selected_child (d : ℕ) (hd : 4 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    nearestSelectedChild d →
    let Γ := directionGraph (cellEmbedding d) (cellEmbedding_injective d)
    letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
    ∃ (aG K D : ℝ), 0 < aG ∧ aG < 1 ∧ 0 < K ∧ 0 ≤ D ∧ ∀ a : ℝ, aG ≤ a → ∀ ha : a ≤ 1,
      let α := ENNReal.ofReal a
      let hα : α ≤ 1 := by simpa [α] using ENNReal.ofReal_le_ofReal ha
      let ν := tickLaw Unit (Fin (2*Γ.Δ)) α hα
      let μ := Measure.infinitePi (fun _ : ℕ => ν)
      (∀ (v : Cell d × Unit) (M : Marks (Cell d) Unit) x,
        (∑' k, μ {ω | (markedJumpVertex Γ.table v M ω k).1=x}) ≤
          ENNReal.ofReal ((a^M.card)⁻¹*K/(1+‖x-v.1‖)^2)) ∧
      (∀ v M, ∀ᵐ ω ∂μ, ∀ z, {k | markedJumpVertex Γ.table v M ω k=z}.Finite) ∧
      ∃ σ : ℝ, 0 < σ ∧ 0.9/d ≤ σ^2 ∧ σ^2 ≤ 1.1/d ∧ (a=1 → σ^2=1/(d:ℝ)) ∧
        (σ^2 • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef ∧
        (∀ n : ℕ, 1 ≤ n → ∀ j : Fin d,
          |(∫ ω, (W d n ω j)^2 ∂law d α hα) - n*σ^2| ≤ D*(n:ℝ)^(0.56:ℝ)) ∧
        (∀ v, Tendsto (vertexJumpHalfLaw Γ.table v ν) atTop (𝓝 (jumpBrownianHalfLaw (σ^2 • 1)))) ∧
        Tendsto (signedJumpHalfLaw (d := d) α hα) atTop (𝓝 (jumpBrownianHalfLaw (σ^2 • 1))) := by
  letI : NeZero d := ⟨by omega⟩
  intro child Γ
  letI : NeZero (2*Γ.Δ) := ⟨Γ.two_Δ_ne_zero⟩
  obtain ⟨c,K,D,half,lt,K0,D0,go⟩ := nearest_scalar_variance_and_compact_limits_of_selected_child hd child
  have fin := ne_top_of_le_ne_top ENNReal.one_ne_top lt.le
  have pos := ENNReal.toReal_pos ((by norm_num : (0:ℝ≥0∞)<2⁻¹).trans_le half).ne' fin
  refine ⟨c.toReal,K,D,pos,?_,K0,D0,?_⟩
  · simpa using (ENNReal.toReal_lt_toReal fin ENNReal.one_ne_top).mpr lt
  intro a low ha α hα ν μ
  have close : c ≤ α := by
    rw [← ENNReal.ofReal_toReal fin]
    exact ENNReal.ofReal_le_ofReal low
  obtain ⟨green,transient,q,θ,_,_,_,_,lo,hi,one,err,V,_,_,_,limits⟩ := go α hα close
  have qpos : 0 < q := (div_pos (by norm_num : (0:ℝ)<0.9)
    (Nat.cast_pos.mpr (by omega : 0<d))).trans_le lo
  refine ⟨?_,transient,Real.sqrt q,Real.sqrt_pos.mpr qpos,?_⟩
  · simpa only [α, ENNReal.toReal_ofReal (pos.le.trans low)] using green
  rw [Real.sq_sqrt qpos.le]
  refine ⟨lo,hi,fun eq => one (by simp [α,eq]),?_,fun n hn j => err n j hn,?_,?_⟩
  · simpa only [inv_inv] using jump_covariance_posdef (1 : Matrix (Fin d) (Fin d) ℝ)
      Matrix.PosDef.one q⁻¹ (inv_pos.mpr qpos)
  · intro v
    apply HalfLine.tendsto_of_restriction_laws
    intro N
    have hN : (0 : ℝ) < (N+1 : ℕ) := by positivity
    simpa only [restrict_vertexJumpHalfLaw, vertexJumpPolygonLaw_eq,
      restrict_jumpBrownianHalfLaw _ _ hN, jumpBrownianLaw, scalar_brownian_root q qpos.le]
      using (limits (N+1 : ℕ) hN).2.2.1
  · apply HalfLine.tendsto_of_restriction_laws
    intro N
    have hN : (0 : ℝ) < (N+1 : ℕ) := by positivity
    simpa only [restrict_signedJumpHalfLaw, restrict_jumpBrownianHalfLaw _ _ hN,
      jumpBrownianLaw, scalar_brownian_root q qpos.le] using (limits (N+1 : ℕ) hN).2.2.2

end ORRW.FreshLatticeSymmetry.NN
