import PathOscillations

/-! # Realizing the proposal word and Brownian path on the coupled space -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal NNReal BigOperators InnerProductSpace
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization GridCoupling

theorem coordinateLaw {A J : Type*} [Fintype J] [MeasurableSpace A]
    (P : Measure A) [IsProbabilityMeasure P] (j : J) :
    MeasurePreserving (fun w : J → A => w j) (Measure.pi (fun _ : J => P)) P := by
  refine ⟨measurable_pi_apply j,?_⟩
  ext S ms
  rw [Measure.map_apply (measurable_pi_apply j) ms]
  change (Measure.pi (fun _ : J => P)) (Function.eval j ⁻¹' S)=_
  rw [← Set.univ_pi_update_univ,Measure.pi_pi]
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ ne;simp [Function.update_of_ne ne]
  · simp

theorem coordinateIndependence {A J : Type*} [Fintype J] [MeasurableSpace A]
    (P : Measure A) [IsProbabilityMeasure P] :
    iIndepFun (fun (j : J) (w : J → A) => w j) (Measure.pi (fun _ : J => P)) := by
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_pi_apply i).aemeasurable)).2
  simp only [(coordinateLaw P _).map_eq,Measure.map_id']

theorem selectRows {A J K : Type*} [Fintype J] [Fintype K] [MeasurableSpace A]
    (P : Measure A) [IsProbabilityMeasure P] (f : K ↪ J) :
    MeasurePreserving (fun (w : J → A) j => w (f j)) (Measure.pi (fun _ : J => P)) (Measure.pi (fun _ : K => P)) := by
  have ind := (coordinateIndependence (J:=J) P).precomp f.injective
  refine ⟨measurable_pi_lambda _ (fun j => measurable_pi_apply _),?_⟩
  have h := (iIndepFun_iff_map_fun_eq_pi_map (fun j : K => (measurable_pi_apply (f j)).aemeasurable)).1 ind
  simpa only [(coordinateLaw P _).map_eq] using h

/-- Flattening or currying a finite iid array preserves its product law. -/
theorem curryRows {A J K : Type*} [Fintype J] [Fintype K] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : Measure A) [IsProbabilityMeasure P] :
    MeasurePreserving (fun (z : J × K → A) (j : J) k => z (j,k))
      (Measure.pi (fun _ : J × K => P)) (Measure.pi (fun _ : J => Measure.pi (fun _ : K => P))) := by
  let f := fun (z : J × K → A) (j : J) k => z (j,k)
  have mf : Measurable f := measurable_of_countable _
  refine ⟨mf,Measure.ext_of_singleton (fun z => ?_)⟩
  rw [Measure.map_apply mf (measurableSet_singleton _)]
  have pre : f ⁻¹' {z}= {fun i : J × K => z i.1 i.2} := by
    ext w
    change f w=z ↔ w=_
    constructor
    · intro h;funext i;exact congrFun (congrFun h i.1) i.2
    · rintro rfl;rfl
  rw [pre,← Set.univ_pi_singleton,Measure.pi_pi,← Set.univ_pi_singleton z,Measure.pi_pi]
  simp_rw [← Set.univ_pi_singleton (z _),Measure.pi_pi]
  exact Fintype.prod_prod_type _

def tickEmbedding (m k l : ℕ) (fit : k*k*l ≤ m) : (Fin k × Fin k) × Fin l ↪ Fin m :=
  ((finProdFinEquiv.prodCongr (Equiv.refl (Fin l))).trans finProdFinEquiv).toEmbedding.trans
    ⟨Fin.castLE fit,Fin.castLE_injective _⟩

theorem tickNumber (m k l : ℕ) (fit : k*k*l ≤ m) (u v : Fin k) (j : Fin l) :
    (tickEmbedding m k l fit ((u,v),j)).val=((u:ℕ)*k+v)*l+j := by
  change (j:ℕ)+l*((v:ℕ)+k*u)=_
  ring

def pieceRows {A : Type*} (m k l : ℕ) (fit : k*k*l ≤ m) (w : Fin m → A) (u v : Fin k) (j : Fin l) :=
  w (tickEmbedding m k l fit ((u,v),j))

theorem pieceRowsLaw {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : Measure A) [IsProbabilityMeasure P] (m k l : ℕ) (fit : k*k*l ≤ m) :
    MeasurePreserving (pieceRows (A:=A) m k l fit) (iid P m) (iid (iid (iid P l) k) k) := by
  have pick := selectRows P (tickEmbedding m k l fit)
  have a := (curryRows (J:=Fin k × Fin k) (K:=Fin l) P).comp pick
  exact (curryRows (J:=Fin k) (K:=Fin k) (iid P l)).comp a

theorem originalGridLaw {A E : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure A) [IsProbabilityMeasure P] (m k l : ℕ) (fit : k*k*l ≤ m) (X : (Fin l → A) → E) :
    MeasurePreserving (fun w j => groupValue X k (pieceRows m k l fit w j)) (iid P m)
      (iid ((iid (iid P l) k).map (groupValue X k)) k) := by
  let R := iid (iid P l) k
  have h : MeasurePreserving (groupValue X k) R (R.map (groupValue X k)) := ⟨measurable_of_countable _,rfl⟩
  haveI : IsProbabilityMeasure (R.map (groupValue X k)) := isProbabilityMeasure_map h.measurable.aemeasurable
  exact (measurePreserving_pi (fun _ : Fin k => R) (fun _ => R.map (groupValue X k)) (fun _ => h)).comp (pieceRowsLaw P m k l fit)

/-- In finite-dimensional Euclidean space the scalar projection laws
determine the vector law. -/
theorem vectorLawFromProjections {d : ℕ} (P Q : Measure (Cell d)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (matchLaw : ∀ u : Cell d, P.map (fun x => ⟪u,x⟫_ℝ)=Q.map (fun x => ⟪u,x⟫_ℝ)) : P=Q := by
  apply Measure.ext_of_charFun
  funext u
  have proj (R : Measure (Cell d)) : charFun R u=charFun (R.map (fun x => ⟪u,x⟫_ℝ)) 1 := by
    have f : Measurable (fun x : Cell d => ⟪u,x⟫_ℝ) := (continuous_const.inner continuous_id).measurable
    rw [charFun_apply,charFun_apply_real,integral_map f.aemeasurable (by apply Measurable.aestronglyMeasurable;fun_prop)]
    simp only [Complex.ofReal_one,one_mul,real_inner_comm u]
  rw [proj P,proj Q,matchLaw]

end ORRW.Theorem11.Coupling

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal NNReal BigOperators InnerProductSpace
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization GridCoupling

/-- Lift both marginals of a coupled vector of endpoints. Each reference
object is sampled conditionally on its own endpoints and retains its full
law. The two equalities hold on a single probability space. -/
theorem liftGrid {S A B E : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace E] [StandardBorelSpace A] [StandardBorelSpace B] [Nonempty A] [Nonempty B]
    (D : MeasurableSet {p : E × E | p.1=p.2}) (grid : Measure S) (U : Measure A) (V : Measure B)
    [IsProbabilityMeasure grid] [IsProbabilityMeasure U] [IsProbabilityMeasure V]
    (g h : S → E) (r : A → E) (s : B → E) (mg : Measurable g) (mh : Measurable h)
    (mr : Measurable r) (ms : Measurable s) (one : grid.map g=U.map r) (two : grid.map h=V.map s) :
    ∃ τ : Measure ((S × A) × B),
      MeasurePreserving (fun z => z.1.1) τ grid ∧ MeasurePreserving (fun z => z.1.2) τ U ∧
      MeasurePreserving Prod.snd τ V ∧ ∀ᵐ z ∂τ, g z.1.1=r z.1.2 ∧ h z.1.1=s z.2 := by
  obtain ⟨ρ,pg,pa,eqr⟩ := extendCouplingAtGrid D grid U g r mg mr one
  haveI : IsProbabilityMeasure ρ := ⟨by rw [←Measure.fst_univ,pg,measure_univ]⟩
  have pp : MeasurePreserving Prod.fst ρ grid := ⟨measurable_fst,pg⟩
  have pu : MeasurePreserving Prod.snd ρ U := ⟨measurable_snd,pa⟩
  have rightLaw : ρ.map (fun z => h z.1)=V.map s := by
    rw [←two,←pp.map_eq,Measure.map_map mh measurable_fst];rfl
  obtain ⟨τ,qr,qb,eqs⟩ := extendCouplingAtGrid D ρ V (fun z => h z.1) s (mh.comp measurable_fst) ms rightLaw
  have qr' : MeasurePreserving Prod.fst τ ρ := ⟨measurable_fst,qr⟩
  refine ⟨τ,pp.comp qr',pu.comp qr',⟨measurable_snd,qb⟩,?_⟩
  exact (qr'.quasiMeasurePreserving.ae eqr).and eqs

private theorem gridProb {A : Type*} [MeasurableSpace A] (P : Measure A) [IsProbabilityMeasure P] (k : ℕ) :
    IsProbabilityMeasure (iid P k) := inferInstance

noncomputable def readIncrement {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : ℝ → Ω → E) (h j : ℕ) (z : Ω) :=
  (Real.sqrt (h:ℝ))⁻¹ • (B ((j:ℝ)*h+h) z-B ((j:ℝ)*h) z)

/-- Scalar increment laws in the definition of Brownian motion imply the
exact law required by the Gaussian member of each endpoint pair. -/
theorem standardizedIncrement {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (B : ℝ → Ω → Cell d) (u : Cell d) (q : ℝ≥0)
    (law : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → P.map (fun z => ⟪u,B t z-B s z⟫_ℝ)=
      gaussianReal 0 (⟨|t-s|,abs_nonneg _⟩*q))
    (h j : ℕ) (hp : 0<h) :
    P.map (fun z => ⟪u,readIncrement B h j z⟫_ℝ)=gaussianReal 0 q := by
  let c := (Real.sqrt (h:ℝ))⁻¹
  let X (z : Ω) := ⟪u,B ((j:ℝ)*h+h) z-B ((j:ℝ)*h) z⟫_ℝ
  have hX := law ((j:ℝ)*h) ((j:ℝ)*h+h) (by positivity) (by positivity)
  have mx : AEMeasurable X P := aemeasurable_of_map_neZero (by change NeZero (P.map (fun z => ⟪u,B ((j:ℝ)*h+h) z-B ((j:ℝ)*h) z⟫_ℝ));rw [hX];infer_instance)
  have eqn := AEMeasurable.map_map_of_aemeasurable (measurable_id'.const_mul c).aemeasurable mx
  unfold X at eqn
  rw [hX,gaussianReal_map_const_mul] at eqn
  simp only [mul_zero,add_sub_cancel_left,abs_of_nonneg (show (0:ℝ) ≤ h by positivity)] at eqn
  simp only [readIncrement,real_inner_smul_right]
  refine eqn.symm.trans ?_
  congr 1;ext
  change c^2*((h:ℝ)*q)=q
  dsimp [c];rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg h),← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hp.ne'),one_mul]

/-- Transfer any oscillation or other event on the reference path through
its marginal map. This also applies to the induced continuous process. -/
theorem projectionLawOnCoupling {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace E]
    {P : Measure A} {Q : Measure B} {p : A → B} (mp : MeasurePreserving p P Q) (f : B → E) (mf : Measurable f) :
    P.map (fun z => f (p z))=Q.map f := by rw [←mp.map_eq,Measure.map_map mf mp.measurable];rfl

/-- The coupled endpoint grid is realized on the original full proposal
word and on a given Brownian reference path. Gaussian increments and
independence are required only of the reference Brownian law. -/
theorem liftActualGrid {d : ℕ} {I L : Type*} [Fintype I] [Fintype L] [Nonempty L]
    [MeasurableSpace L] [MeasurableSingletonClass L] {T : Table (Cell d) I L}
    (ν : Measure (Rows I L)) [IsProbabilityMeasure ν] (o : I) (N m k l : ℕ) (pos : 0<k*l) (fit : k*k*l ≤ m)
    (η : Measure (Cell d × Cell d)) [IsProbabilityMeasure η]
    (left : η.fst=(iid (words ν l) k).map (groupValue (centeredWord T ν o l) k))
    (right : ∀ u, η.snd.map (fun x => ⟪u,x⟫_ℝ)=gaussianReal 0
      ⟨∫ w, ⟪u,centeredWord T ν o N w⟫_ℝ^2 ∂words ν N,integral_nonneg (fun _ => sq_nonneg _)⟩)
    {BΩ : Type*} [MeasurableSpace BΩ] [StandardBorelSpace BΩ] [Nonempty BΩ]
    (β : Measure BΩ) [IsProbabilityMeasure β] (B : ℝ → BΩ → Cell d) (obs : ∀ t, Measurable (B t))
    (ind : iIndepFun (fun j : Fin k => readIncrement B (k*l) j) β)
    (law : ∀ (u : Cell d) (s t : ℝ), 0 ≤ s → 0 ≤ t → β.map (fun z => ⟪u,B t z-B s z⟫_ℝ)=
      gaussianReal 0 (⟨|t-s|,abs_nonneg _⟩*⟨∫ w, ⟪u,centeredWord T ν o N w⟫_ℝ^2 ∂words ν N,integral_nonneg (fun _ => sq_nonneg _)⟩)) :
    let S := Fin k → Cell d × Cell d
    let W := Fin m → Rows I L
    ∃ τ : Measure ((S × W) × BΩ),
      MeasurePreserving (fun z => z.1.1) τ (iid η k) ∧
      MeasurePreserving (fun z => z.1.2) τ (words ν m) ∧ MeasurePreserving Prod.snd τ β ∧
      ∀ᵐ z ∂τ, (∀ j : Fin k, (z.1.1 j).1=groupValue (centeredWord T ν o l) k (pieceRows m k l fit z.1.2 j)) ∧
        ∀ j : Fin k, (z.1.1 j).2=readIncrement B (k*l) j z.2 := by
  intro S W
  let f (z : S) (j : Fin k) := (z j).1
  let g (z : S) (j : Fin k) := (z j).2
  let r (w : W) (j : Fin k) := groupValue (centeredWord T ν o l) k (pieceRows m k l fit w j)
  let b (z : BΩ) (j : Fin k) := readIncrement B (k*l) j z
  have mf : Measurable f := measurable_pi_lambda _ (fun j => measurable_fst.comp (measurable_pi_apply j))
  have mg : Measurable g := measurable_pi_lambda _ (fun j => measurable_snd.comp (measurable_pi_apply j))
  have mb (j : Fin k) : Measurable (fun z => b z j) := measurable_const.smul ((obs _).sub (obs _))
  have hgrid := independentGrid η k
  have row := originalGridLaw ν m k l fit (centeredWord T ν o l)
  have one : (iid η k).map f=(words ν m).map r := hgrid.1.trans (by rw [left,row.map_eq])
  have single (j : Fin k) : β.map (fun z => b z j)=η.snd := by
    haveI : IsProbabilityMeasure (β.map (fun z => b z j)) := isProbabilityMeasure_map (mb j).aemeasurable
    apply vectorLawFromProjections
    intro u
    have mu : Measurable (fun x : Cell d => ⟪u,x⟫_ℝ) := (continuous_const.inner continuous_id).measurable
    rw [Measure.map_map mu (mb j),right u]
    exact standardizedIncrement β B u _ (law u) _ j pos
  have prod := (iIndepFun_iff_map_fun_eq_pi_map (fun j => (mb j).aemeasurable)).1 ind
  have two : (iid η k).map g=β.map b := hgrid.2.trans (by simpa only [single] using prod.symm)
  have diag : MeasurableSet {z : (Fin k → Cell d) × (Fin k → Cell d) | z.1=z.2} := measurableSet_eq_fun measurable_fst measurable_snd
  haveI : Nonempty W := ⟨fun _ _ => (Classical.choice (inferInstance : Nonempty L),false)⟩
  haveI : IsProbabilityMeasure (iid η k) := gridProb η k
  obtain ⟨τ,p,q,v,ev⟩ := liftGrid diag (iid η k) (words ν m) β f g r b mf mg row.measurable
    (measurable_pi_lambda _ mb) one two
  exact ⟨τ,p,q,v,ev.mono (fun _ h => ⟨fun j => congrFun h.1 j,fun j => congrFun h.2 j⟩)⟩

end ORRW.Theorem11.Coupling

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal NNReal BigOperators InnerProductSpace
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization GridCoupling

noncomputable def horizonForm {d : ℕ} {I L : Type*} [Fintype I] [Fintype L]
    [MeasurableSpace L] [MeasurableSingletonClass L] (T : Table (Cell d) I L) (ν : Measure (Rows I L)) (o : I) (N : ℕ) (u : Cell d) : ℝ≥0 :=
  ⟨∫ w, ⟪u,centeredWord T ν o N w⟫_ℝ^2 ∂words ν N,integral_nonneg (fun _ => sq_nonneg _)⟩

/-- Simultaneous excursions of the marked original walk and Brownian motion away
from their respective left endpoints, including the closed remainder interval. -/
noncomputable def windowFailure {d : ℕ} {I L Ω : Type*} (T : Table (Cell d) I L) (i : I)
    (m k : ℕ) (w : Ω → Fin m → Rows I L) (B : ℝ → Ω → Cell d) : Set Ω :=
  let u := (m:ℝ)^(0.47:ℝ)
  let s := fun j : Fin (k+1) => gridStart m k j
  let n := fun j : Fin (k+1) => gridLength m k j
  (⋃ j, {z | ∃ r ≤ n j, ∃ θ ∈ Icc (0:ℝ) 1, (m:ℝ)^(0.06:ℝ)+u <
      ‖walkWindow T i (List.ofFn (w z)) (s j) (n j) r θ‖}) ∪
    ⋃ j, {z | ∃ t ∈ Icc (0:ℝ) 1, u < dist (B ((s j:ℝ)+(n j:ℝ)*t) z) (B (s j) z)}

theorem gridFits (m k : ℕ) : k*k*(m/k^2) ≤ m := by
  simpa only [←sq,mul_comm (k^2)] using Nat.div_mul_le_self m (k^2)

/-- A single probability measure carries all independent Gaussian/ORRW group
pairs, the complete word of marked proposals, and a Brownian reference path.
The error cost, exact endpoint identities and oscillation probabilities apply to
that very measure. The reference process is specified by its usual path and
increment properties; its bridges require no additional estimates. -/
theorem realizedGrid {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L] [Fintype F]
    [MeasurableSpace L] [MeasurableSingletonClass L] {T : Table (Cell d) I L} (G : Geometry F T) :
    ∃ C H : ℝ, 0 ≤ C ∧ 0 ≤ H ∧ ∀ a ha, 2⁻¹ ≤ a → ∀ N, Splices T (tickLaw I L a ha) N →
      ∀ m, 2 ≤ m → m ≤ N →
      let k := gridCount m
      let l := m/k^2
      let ν := tickLaw I L a ha
      let X := centeredWord T ν G.root l
      let S := Fin k → Cell d × Cell d
      let W := Fin m → Rows I L
      ∀ (Ω : Type*) [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] (β : Measure Ω) [IsProbabilityMeasure β] (B : ℝ → Ω → Cell d),
        (∀ z, Continuous (fun t => B t z)) → (∀ t, Measurable (B t)) →
        iIndepFun (fun j : Fin k => readIncrement B (k*l) j) β →
        (∀ (u : Cell d) (s t : ℝ), 0 ≤ s → 0 ≤ t → β.map (fun z => ⟪u,B t z-B s z⟫_ℝ)=
          gaussianReal 0 (⟨|t-s|,abs_nonneg _⟩*horizonForm T ν G.root N u)) →
        ∃ (η : Measure (Cell d × Cell d)) (τ : Measure ((S × W) × Ω)),
          IsProbabilityMeasure τ ∧ η.fst=(iid (words ν l) k).map (groupValue X k) ∧
          (∀ u, η.snd.map (fun x => ⟪u,x⟫_ℝ)=gaussianReal 0 (horizonForm T ν G.root N u)) ∧
          (∫ z, dist z.1 z.2^2 ∂η) ≤ C*(k:ℝ)^(-0.19:ℝ) ∧
          MeasurePreserving (fun z => z.1.1) τ (iid η k) ∧
          MeasurePreserving (fun z => z.1.2) τ (words ν m) ∧ MeasurePreserving Prod.snd τ β ∧
          (∀ᵐ z ∂τ, (∀ j : Fin k, (z.1.1 j).1=groupValue X k (pieceRows m k l (gridFits m k) z.1.2 j)) ∧
            ∀ j : Fin k, (z.1.1 j).2=readIncrement B (k*l) j z.2) ∧
          ∀ i : I, τ.real (windowFailure T i m k (fun z => z.1.2) (fun t z => B t z.2)) ≤ H*(m:ℝ)^(-20.8:ℝ) := by
  obtain ⟨A,D,ap,_,cov⟩ := wordAndHorizonGaussian G
  obtain ⟨C,cp,endpoints⟩ := actualEndpointGrid G
  obtain ⟨H,hp,osc⟩ := jointWindowEstimate G A ap
  refine ⟨C,H,cp,hp,?_⟩
  intro a ha weak N splice m hm mN k l ν X S W Ω _ _ _ β _ B cont obs ind law
  have hk : 0<k := (pieceDimensions m (by omega)).1
  have kl : k^3 ≤ l := gridPieceLower m (by omega)
  have hl : 0<l := (pow_pos hk 3).trans_le kl
  have lN : l ≤ N := (Nat.div_le_self ..).trans mN
  obtain ⟨η,left,_,right,cost,_,_⟩ := endpoints a ha weak N splice k l hk kl lN
  have probF : IsProbabilityMeasure η.fst := by
    rw [left];exact isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  haveI : IsProbabilityMeasure η := ⟨by rw [←Measure.fst_univ,measure_univ]⟩
  obtain ⟨τ,p,q,r,ev⟩ := liftActualGrid ν G.root N m k l (Nat.mul_pos hk hl) (gridFits m k) η left right β B obs ind law
  haveI : IsProbabilityMeasure τ := ⟨by simpa only [Measure.map_apply r.measurable MeasurableSet.univ,Set.preimage_univ,measure_univ] using congrArg (fun μ : Measure Ω => μ Set.univ) r.map_eq⟩
  refine ⟨η,τ,inferInstance,left,right,cost,p,q,r,ev,?_⟩
  have cap := (cov a ha weak N splice l hl lN).2.2
  intro i
  apply osc a ha weak N splice m hm mN i _ τ (fun z => z.1.2) q (fun t z => B t z.2)
    (fun z => cont z.2) (fun t => (obs t).comp r.measurable)
  intro s t hs ht v
  let u := EuclideanSpace.basisFun (Fin d) ℝ v
  let V := horizonForm T ν G.root N u
  refine ⟨⟨|t-s|,abs_nonneg _⟩*V,?_,?_⟩
  · have raw := projectionOfCopy (words ν N) (centeredWord T ν G.root N) u
    have bound : (V:ℝ) ≤ A := by
      refine (gaussianMoments _ _ raw).2.symm.le.trans ?_
      simpa only [u,OrthonormalBasis.norm_eq_one,one_pow,mul_one] using cap u
    change |t-s| * (V:ℝ) ≤ _
    rw [mul_comm];gcongr
  · exact (projectionLawOnCoupling r (fun z => ⟪u,B t z-B s z⟫_ℝ)
      ((continuous_const.inner continuous_id).measurable.comp ((obs t).sub (obs s)))).trans (law u s t hs ht)

end ORRW.Theorem11.Coupling

namespace ORRW.Theorem11.Coupling
#print axioms pieceRowsLaw
#print axioms liftActualGrid
#print axioms realizedGrid
end ORRW.Theorem11.Coupling
