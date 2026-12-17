import GridErrors

/-! # Brownian approximation of the marked proposal walk -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal NNReal BigOperators InnerProductSpace Topology
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization GridCoupling

theorem countGrows : Tendsto gridCount atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num : 0 < (0.20:ℝ))).comp tendsto_natCast_atTop_atTop)

theorem absorbCoefficient (K a b : ℝ) (h : a<b) : ∀ᶠ m : ℕ in atTop, K*(m:ℝ)^a ≤ (m:ℝ)^b := by
  have e := ((tendsto_rpow_atTop (sub_pos.mpr h)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop K
  filter_upwards [e,eventually_ge_atTop 1] with m le hm
  have p : 0<(m:ℝ) := by exact_mod_cast hm
  calc
    _ ≤ (m:ℝ)^(b-a)*(m:ℝ)^a := mul_le_mul_of_nonneg_right le (Real.rpow_nonneg p.le _)
    _ = _ := by rw [← Real.rpow_add p,sub_add_cancel]

/-- All floors, constants and unused ticks are accounted for before the
final probability is compared to m^(-15). -/
theorem gridScaleBudget (d J : ℕ) (C H : ℝ) (cp : 0≤C) (hp : 0≤H) :
    ∀ᶠ m : ℕ in atTop,
    let k := gridCount m
    let l := m/k^2
    2≤m ∧ 2≤l ∧
    (k:ℝ)^2*(C*(m:ℝ)^(0.06:ℝ))+Real.sqrt ((k*l:ℕ):ℝ)*((d:ℝ)*(2*(k:ℝ)^(0.44:ℝ)))+
      ((m:ℝ)^(0.06:ℝ)+2*(m:ℝ)^(0.47:ℝ)) ≤ (m:ℝ)^(0.49:ℝ) ∧
    (k:ℝ)^2*(1/(m:ℝ)^200+(J:ℝ)*(5/(l:ℝ)^199))+
      (d:ℝ)*(2*(k:ℝ)^(-85:ℝ))+H*(m:ℝ)^(-20.8:ℝ) ≤ (m:ℝ)^(-15:ℝ) := by
  let D := C+4*(d:ℝ)+3
  let A := ((1+5*(J:ℝ))+2*d)*2^85+H
  filter_upwards [eventually_ge_atTop 2,countGrows.eventually_ge_atTop 2,
    absorbCoefficient D 0.488 0.49 (by norm_num),absorbCoefficient A (-17) (-15) (by norm_num)] with m hm hk dist prob
  intro k l
  have kp : 1 ≤ k := by change 2≤k at hk;omega
  have kl := gridPieceLower m (by omega)
  change k^3 ≤ l at kl
  have kn : k ≤ l := (Nat.le_self_pow (by decide : 3≠0) k).trans kl
  have lm : l ≤ m := Nat.div_le_self .. 
  have mo : 1≤(m:ℝ) := by exact_mod_cast (show 1≤m by omega)
  have ko : 1≤(k:ℝ) := by exact_mod_cast kp
  have mp : 0<(m:ℝ) := zero_lt_one.trans_le mo
  have kp' : 0<(k:ℝ) := zero_lt_one.trans_le ko
  have lp : 0<(l:ℝ) := kp'.trans_le (by exact_mod_cast kn)
  have ku : (k:ℝ) ≤ (m:ℝ)^(0.20:ℝ) := Nat.floor_le (Real.rpow_nonneg mp.le _)
  have lk : (m:ℝ)^(0.20:ℝ) ≤ 2*k := by
    have z : (m:ℝ)^(0.20:ℝ)<(k:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  obtain ⟨_,kk,ll⟩ := pieceDimensions m (by omega)
  change ((k^2:ℕ):ℝ) ≤ _ at kk
  change (l:ℝ) ≤ _ at ll
  push_cast at kk
  have xy (x y : ℝ) : (m:ℝ)^x*(m:ℝ)^y=(m:ℝ)^(x+y) := (Real.rpow_add mp ..).symm
  have sq : Real.sqrt ((k*l:ℕ):ℝ) ≤ 2*(m:ℝ)^(0.40:ℝ) := by
    rw [Real.sqrt_le_left (by positivity),mul_pow,←Real.rpow_natCast ((m:ℝ)^(0.40:ℝ)) 2,← Real.rpow_mul mp.le]
    push_cast
    calc
      _ ≤ (m:ℝ)^(0.20:ℝ)*(4*(m:ℝ)^(0.60:ℝ)) := mul_le_mul ku ll (Nat.cast_nonneg _) (Real.rpow_nonneg mp.le _)
      _ = _ := by rw [mul_left_comm,xy];norm_num
  have sm : (k:ℝ)^2*(C*(m:ℝ)^(0.06:ℝ)) ≤ C*(m:ℝ)^(0.46:ℝ) := by
    refine (mul_le_mul_of_nonneg_right kk (by positivity)).trans_eq ?_
    rw [mul_left_comm,xy];norm_num
  have pg : (k:ℝ)^(0.44:ℝ) ≤ (m:ℝ)^(0.088:ℝ) := by
    refine (Real.rpow_le_rpow kp'.le ku (by norm_num : 0≤(0.44:ℝ))).trans_eq ?_
    rw [←Real.rpow_mul mp.le];norm_num
  have g : Real.sqrt ((k*l:ℕ):ℝ)*((d:ℝ)*(2*(k:ℝ)^(0.44:ℝ))) ≤ 4*d*(m:ℝ)^(0.488:ℝ) := by
    calc
      _ ≤ (2*(m:ℝ)^(0.40:ℝ))*((d:ℝ)*(2*(m:ℝ)^(0.088:ℝ))) := by gcongr
      _ = _ := by
        rw [show (2*(m:ℝ)^(0.40:ℝ))*((d:ℝ)*(2*(m:ℝ)^(0.088:ℝ)))=4*d*((m:ℝ)^(0.40:ℝ)*(m:ℝ)^(0.088:ℝ)) by ring,xy];norm_num
  have up (e : ℝ) (h : e≤0.488) := Real.rpow_le_rpow_of_exponent_le mo h
  have walk := sm.trans (mul_le_mul_of_nonneg_left (up _ (by norm_num)) cp)
  have norm : (k:ℝ)^(-85:ℝ) ≤ 2^85*(m:ℝ)^(-17:ℝ) := by
    have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos mp (0.20:ℝ)) lk (by norm_num : (-85:ℝ)≤0)
    rw [← Real.rpow_mul mp.le,Real.mul_rpow (by norm_num : (0:ℝ)≤2) kp'.le] at h
    rw [show (0.20:ℝ)* -85= -17 by norm_num] at h
    have id : (2:ℝ)^(-85:ℝ)*(2:ℝ)^85=1 := by norm_num
    calc
      _ = ((2:ℝ)^(-85:ℝ)*(k:ℝ)^(-85:ℝ))*2^85 := by rw [mul_right_comm,id,one_mul]
      _ ≤ _ := by rw [mul_comm ((2:ℝ)^85) ((m:ℝ)^(-17:ℝ))];exact mul_le_mul_of_nonneg_right h (by positivity)
  have bound (x : ℝ) (ex : ℕ) (lo : (k:ℝ)≤x) (he : 87≤ex) : (k:ℝ)^2/x^ex ≤ (k:ℝ)^(-85:ℝ) := by
    have xp := kp'.trans_le lo
    rw [Real.rpow_neg kp'.le,show (85:ℝ)=((85:ℕ):ℝ) by norm_num,Real.rpow_natCast,←one_div,div_le_div_iff₀ (pow_pos xp _) (pow_pos kp' _)]
    rw [←pow_add,one_mul]
    exact (pow_le_pow_right₀ ko he).trans (pow_le_pow_left₀ kp'.le lo ex)
  have b₁ := bound (m:ℝ) 200 (by exact_mod_cast kn.trans lm) (by decide)
  have b₂ := bound (l:ℝ) 199 (by exact_mod_cast kn) (by decide)
  have poly : (k:ℝ)^2*(1/(m:ℝ)^200+(J:ℝ)*(5/(l:ℝ)^199)) ≤ (1+5*J)*(k:ℝ)^(-85:ℝ) := by
    calc
      _ = (k:ℝ)^2/(m:ℝ)^200+(5*J)*((k:ℝ)^2/(l:ℝ)^199) := by ring
      _ ≤ (k:ℝ)^(-85:ℝ)+(5*J)*(k:ℝ)^(-85:ℝ) := add_le_add b₁ (mul_le_mul_of_nonneg_left b₂ (by positivity))
      _ = _ := by ring
  refine ⟨hm,by change 2≤k at hk;omega,?_,?_⟩
  · refine le_trans ?_ dist
    dsimp only [D]
    linarith only [walk,g,up 0.06 (by norm_num),up 0.47 (by norm_num)]
  · refine le_trans ?_ prob
    have h := mul_le_mul_of_nonneg_left norm (show 0≤(1+5*(J:ℝ))+2*d by positivity)
    have b := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le mo (by norm_num : (-20.8:ℝ)≤ -17)) hp
    dsimp only [A]
    linarith only [poly,h,b]

end ORRW.Theorem11.Coupling

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal NNReal BigOperators InnerProductSpace
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization GridCoupling

theorem prefixNext {d k : ℕ} (z : Fin k → Cell d × Cell d) (j : ℕ) (hj : j<k) :
    gridDeviation z (j+1)=gridDeviation z j+((z ⟨j,hj⟩).1-(z ⟨j,hj⟩).2) := by
  have nxt : prefixSet k (j+1)=insert ⟨j,hj⟩ (prefixSet k j) := by
    ext r;simp only [prefixSet,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff];omega
  have no : (⟨j,hj⟩ : Fin k) ∉ prefixSet k j := by simp [prefixSet]
  rw [gridDeviation,nxt,Finset.sum_insert no,add_comm];rfl

theorem sumGroup {d : ℕ} {A : Type*} (k l : ℕ) (hk : 0<k) (f : A → Cell d) (w : Fin k → A) :
    Real.sqrt ((k*l:ℕ):ℝ) • groupValue f k w=∑ i, Real.sqrt (l:ℝ) • f (w i) := by
  have kp : Real.sqrt (k:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hk)).ne'
  simp only [groupValue,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg k),smul_smul,mul_right_comm (Real.sqrt (k:ℝ)),mul_inv_cancel₀ kp,one_mul,total,Finset.smul_sum]

theorem groupTelescope {d : ℕ} {I L : Type*} (T : Table (Cell d) I L) (s : I) (w : List (Rows I L))
    (k l j : ℕ) :
    ∑ i : Fin k, markedIncrement T s w ((j*k+i.val)*l) l=
      pos T s w ((j+1)*k*l)-pos T s w (j*k*l) := by
  let f (p : ℕ) := pos T s w ((j*k+p)*l)
  have eqn (p) : markedIncrement T s w ((j*k+p)*l) l=f (p+1)-f p := by
    dsimp only [markedIncrement,f];congr 2;ring
  simp only [eqn]
  rw [Fin.sum_univ_eq_sum_range (fun p => f (p+1)-f p),Finset.sum_range_sub]
  dsimp only [f];rw [Nat.add_zero,show (j*k+k)*l=(j+1)*k*l by ring]

theorem brownDifference {d : ℕ} {Ω : Type*} (B : ℝ → Ω → Cell d) (w : Ω) (h j : ℕ) (hp : 0<h) :
    Real.sqrt (h:ℝ) • readIncrement B h j w=B (((j+1)*h:ℕ):ℝ) w-B ((j*h:ℕ):ℝ) w := by
  have sp : Real.sqrt (h:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hp)).ne'
  simp only [readIncrement,smul_smul,mul_inv_cancel₀ sp,one_smul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,add_mul,one_mul]

/-- Telescoping the original marked displacements and the coupled Gaussian
increments identifies the error at every left grid endpoint. -/
theorem trackEndpoints {d : ℕ} {I L Ω : Type*} [Fintype I] [Fintype L] [MeasurableSpace L]
    (T : Table (Cell d) I L) (ν : Measure (Rows I L)) (s o : I) (m k l : ℕ)
    (hk : 0<k) (hl : 0<l) (fit : k*k*l≤m) (w : Fin m → Rows I L)
    (z : Fin k → Cell d × Cell d) (B : ℝ → Ω → Cell d) (q : Ω) (δ : ℝ) (dp : 0≤δ)
    (root : ∀ j : Fin k, (z j).1=groupValue (centeredWord T ν o l) k (pieceRows m k l fit w j))
    (gauss : ∀ j : Fin k, (z j).2=readIncrement B (k*l) j q)
    (pieces : w ∉ pieceFailure T ν s o m k l fit δ) (j : ℕ) (hj : j≤k) :
    ‖pos T s (List.ofFn w) (j*(k*l))-(B ((j*(k*l):ℕ):ℝ) q-B 0 q)‖ ≤
      (k:ℝ)^2*δ+Real.sqrt ((k*l:ℕ):ℝ)*‖gridDeviation z j‖ := by
  let h := k*l
  let σ := Real.sqrt (h:ℝ)
  let f (j : ℕ) := pos T s (List.ofFn w) (j*h)
  let g (j : ℕ) := B ((j*h:ℕ):ℝ) q-B 0 q
  have step (p : Fin k) : ‖(f (p.val+1)-f p.val)-σ • (z p).1‖ ≤ (k:ℝ)*δ := by
    have each (i : Fin k) : ‖markedIncrement T s (List.ofFn w) ((p.val*k+i.val)*l) l-
        Real.sqrt (l:ℝ) • centeredWord T ν o l (pieceRows m k l fit w p i)‖ ≤ δ :=
      le_of_not_gt (fun hh => pieces (Set.mem_iUnion_of_mem p (Set.mem_iUnion_of_mem i hh)))
    have ef : f (p.val+1)-f p.val=∑ i : Fin k, markedIncrement T s (List.ofFn w) ((p.val*k+i.val)*l) l := by
      rw [groupTelescope];simp only [f,h,Nat.mul_assoc]
    rw [ef,root p,sumGroup k l hk,←Finset.sum_sub_distrib]
    exact (norm_sum_le ..).trans (by simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => each i))
  have brown (p : Fin k) : g (p.val+1)-g p.val=σ • (z p).2 := by
    rw [gauss p,brownDifference _ _ _ _ (Nat.mul_pos hk hl)]
    dsimp only [g,h];abel
  have bound (n : ℕ) (hn : n≤k) : ‖f n-g n-σ • gridDeviation z n‖ ≤ (n:ℝ)*((k:ℝ)*δ) := by
    induction n with
    | zero =>
      simp [f,g,pos,run,h,gridDeviation,prefixSet]
    | succ n ih =>
      have lt : n<k := by omega
      let p : Fin k := ⟨n,lt⟩
      have eqn : f (n+1)-g (n+1)-σ • gridDeviation z (n+1)=
          (f n-g n-σ • gridDeviation z n)+((f (n+1)-f n)-σ • (z p).1) := by
        have bb : g (n+1)=g n+σ • (z p).2 := by have bb := brown p;change g (n+1)-g n=_ at bb;rw [←bb];abel
        rw [bb,prefixNext z n lt,smul_add,smul_sub];dsimp only [p];abel
      rw [eqn]
      have le := (norm_add_le ..).trans (add_le_add (ih (by omega)) (step p))
      simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul] using le
  have hi := bound j hj
  have norm := norm_add_le (f j-g j-σ • gridDeviation z j) (σ • gridDeviation z j)
  simp only [sub_add_cancel,norm_smul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ σ from Real.sqrt_nonneg _)] at norm
  have num : (j:ℝ)*((k:ℝ)*δ) ≤ (k:ℝ)^2*δ := by
    simpa only [sq,mul_assoc] using mul_le_mul_of_nonneg_right (show (j:ℝ)≤k by exact_mod_cast hj) (mul_nonneg (Nat.cast_nonneg k) dp)
  exact norm.trans (add_le_add_right (hi.trans num) _)

end ORRW.Theorem11.Coupling

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal NNReal BigOperators InnerProductSpace
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization GridCoupling

/-- Linear interpolation in proposal time. At the last integer the
coefficient of the following position is zero. -/
noncomputable def proposalPath {d : ℕ} {I L : Type*} (T : Table (Cell d) I L) (s : I) {m : ℕ}
    (w : Fin m → Rows I L) (t : ℝ) :=
  let n := ⌊t⌋₊
  let θ := t-(n:ℝ)
  (1-θ) • pos T s (List.ofFn w) n+θ • pos T s (List.ofFn w) (n+1)

theorem timeWindow (m k : ℕ) (hp : 0<k*(m/k^2)) (t : ℝ) (ht : t∈Icc (0:ℝ) (m:ℝ)) :
    ∃ j : Fin (k+1),
      let c := gridStart m k j
      let h := gridLength m k j
      c ≤ ⌊t⌋₊ ∧ ⌊t⌋₊ ≤ c+h ∧ t ≤ ((c+h:ℕ):ℝ) ∧ (⌊t⌋₊<c+h ∨ t=(⌊t⌋₊:ℝ)) := by
  let n := ⌊t⌋₊
  let h := k*(m/k^2)
  let p := min (n/h) k
  have low : p*h ≤ n := (Nat.mul_le_mul_right h (min_le_left ..)).trans (Nat.div_mul_le_self ..)
  have fl : (n:ℝ) ≤ t := Nat.floor_le ht.1
  have ub : n ≤ m := by exact_mod_cast fl.trans ht.2
  have pcap : p≤k := min_le_right .. 
  refine ⟨⟨p,by omega⟩,?_⟩
  have eqn : gridStart m k p=p*h := Nat.mul_assoc .. 
  dsimp only
  rw [eqn]
  by_cases last : p=k
  · have end_ : p*h+gridLength m k p=m := by rw [←eqn,last,lastWindowEnds]
    rw [end_]
    have either : n<m ∨ t=(n:ℝ) := by
      rcases lt_or_eq_of_le ub with a|a
      · exact Or.inl a
      · exact Or.inr (le_antisymm (by simpa only [a] using ht.2) fl)
    exact ⟨low,ub,ht.2,either⟩
  · have pe : p=n/h := min_eq_left (by dsimp [p] at last;omega)
    have nh : n < p*h+h := by
      rw [pe,Nat.mul_comm (n/h) h];have a := Nat.div_add_mod n h;have b : n%h<h := Nat.mod_lt n hp;omega
    have st : gridLength m k p=h := if_neg last
    rw [st]
    exact ⟨low,nh.le,(Nat.lt_of_floor_lt nh).le,Or.inl nh⟩

/-- Deterministically extend a left-endpoint estimate to every real time.
The choice of a closed window also covers m when the remainder is empty. -/
theorem fromWindows {d : ℕ} {I L Ω : Type*} (T : Table (Cell d) I L) (s : I) (m k : ℕ)
    (hp : 0<k*(m/k^2)) (w : Ω → Fin m → Rows I L) (B : ℝ → Ω → Cell d) (z : Ω) (R : ℝ)
    (grid : ∀ j : Fin (k+1), ‖pos T s (List.ofFn (w z)) (gridStart m k j)-
      (B (gridStart m k j) z-B 0 z)‖ ≤ R)
    (osc : z ∉ windowFailure T s m k w B) (t : ℝ) (ht : t∈Icc (0:ℝ) (m:ℝ)) :
    ‖proposalPath T s (w z) t-(B t z-B 0 z)‖ ≤ R+((m:ℝ)^(0.06:ℝ)+2*(m:ℝ)^(0.47:ℝ)) := by
  obtain ⟨j,hl,hh,tr,either⟩ := timeWindow m k hp t ht
  let c := gridStart m k j
  let h := gridLength m k j
  let n := ⌊t⌋₊
  let r := n-c
  let θ := t-(n:ℝ)
  have nc : c+r=n := by dsimp [c,r,n];omega
  have rh : r≤h := by change n≤c+h at hh;omega
  have tp : 0≤θ := sub_nonneg.mpr (Nat.floor_le ht.1)
  have t1 : θ ≤ 1 := by have q := Nat.lt_floor_add_one t;dsimp [θ,n];linarith
  let v := walkWindow T s (List.ofFn (w z)) c h r θ
  let x := pos T s (List.ofFn (w z)) c
  have ww : ‖v‖ ≤ (m:ℝ)^(0.06:ℝ)+(m:ℝ)^(0.47:ℝ) :=
    le_of_not_gt (fun fail => osc (Or.inl (Set.mem_iUnion_of_mem j ⟨r,rh,θ,⟨tp,t1⟩,fail⟩)))
  have eqn : proposalPath T s (w z) t=x+v := by
    change (1-θ) • pos T s (List.ofFn (w z)) n+θ • pos T s (List.ofFn (w z)) (n+1)=_
    rcases either with lt|last
    · have hr : r+1≤h := by change n<c+h at lt;omega
      dsimp only [v,x,walkWindow];rw [min_eq_left hr,← Nat.add_assoc,nc,smul_sub,smul_sub,sub_smul,one_smul];module
    · have zero : θ=0 := sub_eq_zero.mpr last
      simp only [v,x,walkWindow,zero,sub_zero,one_smul,zero_smul,add_zero,nc];abel
  have c0 : (c:ℝ) ≤ t := (show (c:ℝ) ≤ n by exact_mod_cast hl).trans (Nat.floor_le ht.1)
  have tr' : t ≤ (c:ℝ)+h := by simpa only [Nat.cast_add] using tr
  obtain ⟨a,ha,te⟩ : ∃ a∈Icc (0:ℝ) 1, (c:ℝ)+(h:ℝ)*a=t := by
    by_cases h0 : h=0
    · refine ⟨0,⟨le_rfl,zero_le_one⟩,?_⟩
      simp only [h0,Nat.cast_zero,add_zero] at tr'
      simp only [mul_zero,add_zero];exact le_antisymm c0 tr'
    · have hpos : 0<(h:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
      exact ⟨(t-c)/h,⟨div_nonneg (sub_nonneg.mpr c0) hpos.le,(div_le_one hpos).2 (by linarith)⟩,
        by field_simp⟩
  have bw : dist (B t z) (B c z) ≤ (m:ℝ)^(0.47:ℝ) := by
    apply le_of_not_gt
    intro hz
    apply osc (Or.inr (Set.mem_iUnion_of_mem j ⟨a,ha,?_⟩))
    change _ < dist (B ((c:ℝ)+h*a) z) (B c z);rwa [te]
  have bwn : ‖B c z-B t z‖ ≤ (m:ℝ)^(0.47:ℝ) := by rwa [←dist_eq_norm,dist_comm]
  let p := x-(B c z-B 0 z)
  have point : proposalPath T s (w z) t-(B t z-B 0 z)=(p+v)+(B c z-B t z) := by rw [eqn];dsimp only [p];abel
  rw [point]
  have e := (norm_add_le (p+v) (B c z-B t z)).trans (add_le_add_right (norm_add_le p v) _)
  have g : ‖p‖ ≤ R := grid j
  linarith only [e,g,ww,bwn]

end ORRW.Theorem11.Coupling

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal NNReal BigOperators InnerProductSpace
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization GridCoupling

private theorem transferredEvent {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω} {Q : Measure E}
    {f : Ω → E} (mp : MeasurePreserving f P Q) (S : Set E) (ms : MeasurableSet S) :
    P.real (f ⁻¹' S)=Q.real S := by rw [←mp.map_eq,measureReal_def,measureReal_def,Measure.map_apply mp.measurable ms]

/-- The path estimate in Lemma 3.1 on the proposal clock. The constants and
the lower cutoff precede the reinforcement parameter, horizon and starting
type. Given a Brownian reference with the stated covariance, a joint law is
constructed. Its word marginal is exactly the original marked-row law. -/
theorem proposalBrownianCoupling {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L] [Fintype F]
    [MeasurableSpace L] [MeasurableSingletonClass L] {T : Table (Cell d) I L} (G : Geometry F T) :
    ∃ m₀ : ℕ, ∀ m≥m₀, ∀ a ha, 2⁻¹≤a → ∀ N, m≤N → Splices T (tickLaw I L a ha) N →
    let ν := tickLaw I L a ha
    let k := gridCount m
    let l := m/k^2
    let S := Fin k → Cell d × Cell d
    let W := Fin m → Rows I L
    ∀ (Ω : Type*) [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] (β : Measure Ω) [IsProbabilityMeasure β] (B : ℝ → Ω → Cell d),
      (∀ z, Continuous (fun t => B t z)) → (∀ t, Measurable (B t)) →
      iIndepFun (fun j : Fin k => readIncrement B (k*l) j) β →
      (∀ (u : Cell d) (s t : ℝ), 0≤s → 0≤t → β.map (fun z => ⟪u,B t z-B s z⟫_ℝ)=
        gaussianReal 0 (⟨|t-s|,abs_nonneg _⟩*horizonForm T ν G.root N u)) →
      ∃ τ : Measure ((S × W) × Ω), IsProbabilityMeasure τ ∧
        MeasurePreserving (fun z => z.1.2) τ (words ν m) ∧ MeasurePreserving Prod.snd τ β ∧
        ∀ i : I, τ.real {z | ∃ t∈Icc (0:ℝ) (m:ℝ),
          (m:ℝ)^(0.49:ℝ)<‖proposalPath T i z.1.2 t-(B t z.2-B 0 z.2)‖} ≤ (m:ℝ)^(-15:ℝ) := by
  classical
  obtain ⟨C,H,cp,hp,joint⟩ := realizedGrid G
  obtain ⟨J,jp,marked⟩ := originalPieceBudget G
  have all := (gridScaleBudget d (Fintype.card I) J H jp hp).and (countGrows.eventually (actualGridTail G C cp))
  obtain ⟨m₀,beyond⟩ := eventually_atTop.1 all
  refine ⟨m₀,?_⟩
  intro m large a ha weak N mN splice ν k l S W Ω _ _ _ β _ B cont obs ind law
  obtain ⟨bud,ends⟩ := beyond m large
  obtain ⟨hm,hl,limit,pay⟩ := bud
  have hk : 0<k := (pieceDimensions m (by omega)).1
  have lp : 0<l := by change 2≤l at hl;omega
  have lm : l≤m := Nat.div_le_self ..
  let fit := gridFits m k
  let σ := Real.sqrt ((k*l:ℕ):ℝ)
  let δ := J*(m:ℝ)^(0.06:ℝ)
  let U := (d:ℝ)*(2*(k:ℝ)^(0.44:ℝ))
  have dp : 0≤δ := mul_nonneg jp (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  obtain ⟨η,τ,pr,left,right,cost,p,q,r,ok,osc⟩ := joint a ha weak N splice m hm mN Ω β B cont obs ind law
  letI : IsProbabilityMeasure τ := pr
  have probF : IsProbabilityMeasure η.fst := by rw [left];exact isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  haveI : IsProbabilityMeasure η := ⟨by rw [←Measure.fst_univ,measure_univ]⟩
  refine ⟨τ,pr,q,r,?_⟩
  intro i
  let O := pieceFailure T ν i G.root m k l fit δ
  let E := ⋃ j : Fin (k+1), {z : S | U<‖gridDeviation z j‖}
  let A := (fun z : (S × W) × Ω => z.1.2) ⁻¹' O
  let D := (fun z : (S × W) × Ω => z.1.1) ⁻¹' E
  let V := windowFailure T i m k (fun z : (S × W) × Ω => z.1.2) (fun t z => B t z.2)
  let bad := {z : (S × W) × Ω | ∃ t∈Icc (0:ℝ) (m:ℝ), (m:ℝ)^(0.49:ℝ)<‖proposalPath T i z.1.2 t-(B t z.2-B 0 z.2)‖}
  have me : MeasurableSet E := by
    apply MeasurableSet.iUnion
    intro j
    apply measurableSet_lt measurable_const
    exact (Finset.measurable_sum _ (fun h _ => (measurable_fst.comp (measurable_pi_apply h)).sub (measurable_snd.comp (measurable_pi_apply h)))).norm
  have pa : τ.real A ≤ (k:ℝ)^2*(1/(m:ℝ)^200+(Fintype.card I:ℝ)*(5/(l:ℝ)^199)) := by
    rw [show τ.real A=(words ν m).real O from transferredEvent q O (Set.to_countable O).measurableSet]
    exact marked a ha weak N splice m k l hm mN hl lm fit i
  have pe : τ.real D ≤ (d:ℝ)*(2*(k:ℝ)^(-85:ℝ)) := by
    rw [show τ.real D=(iid η k).real E from transferredEvent p E me]
    exact ends a ha weak N splice l lp (lm.trans mN) η left right cost
  have pv : τ.real V ≤ H*(m:ℝ)^(-20.8:ℝ) := osc i
  let exceptions : Set ((S × W) × Ω) := (A ∪ D) ∪ V
  have inc : bad ≤ᵐ[τ] exceptions := by
    filter_upwards [ok] with z ev
    intro bz
    change z ∈ ((A ∪ D) ∪ V)
    apply Classical.byContradiction
    intro avoid
    obtain ⟨ab,clear⟩ := not_or.mp avoid
    obtain ⟨ac,de⟩ := not_or.mp ab
    have grid (j : Fin (k+1)) : ‖pos T i (List.ofFn z.1.2) (gridStart m k j)-
        (B (gridStart m k j) z.2-B 0 z.2)‖ ≤ (k:ℝ)^2*δ+σ*U := by
      have h := trackEndpoints T ν i G.root m k l hk lp fit z.1.2 z.1.1 B z.2 δ dp ev.1 ev.2 ac j (by have := j.isLt;omega)
      have gd : ‖gridDeviation z.1.1 j‖ ≤ U := le_of_not_gt (fun hh => de (Set.mem_iUnion_of_mem j hh))
      have se : gridStart m k j=j.val*(k*l) := Nat.mul_assoc .. 
      rw [se]
      exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_left gd (Real.sqrt_nonneg _)) _)
    obtain ⟨t,ht,far⟩ := bz
    have bound := fromWindows T i m k (Nat.mul_pos hk lp) (fun z : (S × W) × Ω => z.1.2) (fun t z => B t z.2) z _
      grid clear t ht
    exact (not_lt_of_ge (bound.trans limit)) far
  have h : τ.real bad ≤ τ.real ((A∪D)∪V) := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae inc)
  exact h.trans ((measureReal_union_le ..).trans ((add_le_add_right (measureReal_union_le ..) _).trans
    ((add_le_add (add_le_add pa pe) pv).trans pay)))

end ORRW.Theorem11.Coupling

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal NNReal BigOperators InnerProductSpace
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization GridCoupling

section Reference
variable {J Ω : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableSpace Ω] {d : ℕ}
variable (R : Measure J) (f : J → Cell d)

omit [MeasurableSingletonClass J] in
theorem copySub (v w : J → ℝ) : gaussianCopy R f (v-w)=gaussianCopy R f v-gaussianCopy R f w := by
  simp only [gaussianCopy,Pi.sub_apply,mul_sub,sub_smul,Finset.sum_sub_distrib]

omit [MeasurableSingletonClass J] in
theorem copySmul (s : ℝ) (w : J → ℝ) : gaussianCopy R f (s • w)=s • gaussianCopy R f w := by
  simp only [gaussianCopy,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul,mul_left_comm]

noncomputable def weightedPath (U : ℝ → Ω → J → ℝ) (t : ℝ) (z : Ω) := gaussianCopy R f (U t z)

omit [MeasurableSingletonClass J] [MeasurableSpace Ω] in
theorem weightedIncrement (U : ℝ → Ω → J → ℝ) (h j : ℕ) (z : Ω) :
    readIncrement (weightedPath R f U) h j z=
      gaussianCopy R f ((Real.sqrt (h:ℝ))⁻¹ • (U ((j:ℝ)*h+h) z-U ((j:ℝ)*h) z)) := by
  rw [copySmul,copySub];rfl

/-- The Brownian comparator for the ORRW covariance is a fixed linear
image of an ordinary standard Brownian path. This construction allows
singular covariance and uses a single time-independent linear map. -/
theorem brownianFromStandard [IsProbabilityMeasure R] (P : Measure Ω) (U : ℝ → Ω → J → ℝ)
    (obs : ∀ t, Measurable (U t)) (cont : ∀ z i, Continuous (fun t => U t z i))
    (law : ∀ s t : ℝ, 0≤s → 0≤t → P.map (fun z => U t z-U s z)=
      (standardNormals J).map (fun w => Real.sqrt |t-s| • w)) :
    (∀ z, Continuous (fun t => weightedPath R f U t z)) ∧ (∀ t, Measurable (weightedPath R f U t)) ∧
    (∀ (u : Cell d) (s t : ℝ), 0≤s → 0≤t → P.map (fun z => ⟪u,weightedPath R f U t z-weightedPath R f U s z⟫_ℝ)=
      gaussianReal 0 (⟨|t-s|,abs_nonneg _⟩*⟨∫ w, ⟪u,f w⟫_ℝ^2 ∂R,integral_nonneg (fun _ => sq_nonneg _)⟩)) ∧
    ∀ k h : ℕ, iIndepFun (fun (j : Fin k) (z : Ω) => (Real.sqrt (h:ℝ))⁻¹ • (U ((j:ℝ)*h+h) z-U ((j:ℝ)*h) z)) P →
      iIndepFun (fun j : Fin k => readIncrement (weightedPath R f U) h j) P := by
  refine ⟨fun z => continuous_finset_sum _ (fun i _ => (continuous_const.mul (cont z i)).smul continuous_const),
    fun t => (measurableCopy ..).comp (obs t),?_,?_⟩
  · intro u s t hs ht
    let c := Real.sqrt |t-s|
    let g := fun y => ⟪u,gaussianCopy R f y⟫_ℝ
    have mg : Measurable g := (continuous_const.inner continuous_id).measurable.comp (measurableCopy ..)
    have mf : Measurable (fun z => U t z-U s z) := (obs t).sub (obs s)
    have ms : Measurable (fun w : J → ℝ => c • w) := measurable_const.smul measurable_id
    have a := projectionOfCopy R f u
    have scale := Measure.map_map (μ:=standardNormals J) (measurable_id'.const_mul c) mg
    rw [show (standardNormals J).map g=_ from a,gaussianReal_map_const_mul,mul_zero] at scale
    have eq₁ : (fun z => ⟪u,weightedPath R f U t z-weightedPath R f U s z⟫_ℝ)=g ∘ (fun z => U t z-U s z) := by
      funext z;dsimp only [weightedPath,g,Function.comp_apply];rw [copySub]
    have eq₂ : g ∘ (fun w : J→ℝ => c • w)=(fun x : ℝ => c*x) ∘ g := by
      funext w;dsimp only [g,Function.comp_apply];rw [copySmul,real_inner_smul_right]
    rw [eq₁,←Measure.map_map mg mf,law s t hs ht,Measure.map_map mg ms,eq₂,←scale]
    congr 1
    have dens : (⟨c^2,sq_nonneg c⟩ : ℝ≥0)=⟨|t-s|,abs_nonneg _⟩ := Subtype.ext (Real.sq_sqrt (abs_nonneg _))
    rw [dens]
  · intro k h ind
    simp_rw [funext (weightedIncrement R f U h _)]
    exact ind.comp (fun _ => gaussianCopy R f) (fun _ => measurableCopy ..)

end Reference

/-- The path bound with a standard Brownian reference. The Gaussian law
at the target covariance is now a conclusion of the ORRW construction. -/
theorem proposalCouplingFromStandard {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L] [Fintype F]
    [MeasurableSpace L] [MeasurableSingletonClass L] {T : Table (Cell d) I L} (G : Geometry F T) :
    ∃ m₀ : ℕ, ∀ m≥m₀, ∀ a ha, 2⁻¹≤a → ∀ N, m≤N → Splices T (tickLaw I L a ha) N →
    let ν := tickLaw I L a ha
    let k := gridCount m
    let h := k*(m/k^2)
    let J := Fin N → Rows I L
    let R := words ν N
    let f := centeredWord T ν G.root N
    let S := Fin k → Cell d × Cell d
    let W := Fin m → Rows I L
    ∀ (Ω : Type*) [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (U : ℝ → Ω → J → ℝ), (∀ z i, Continuous (fun t => U t z i)) → (∀ t, Measurable (U t)) →
      iIndepFun (fun (j : Fin k) (z : Ω) => (Real.sqrt (h:ℝ))⁻¹ • (U ((j:ℝ)*h+h) z-U ((j:ℝ)*h) z)) P →
      (∀ s t : ℝ, 0≤s → 0≤t → P.map (fun z => U t z-U s z)=(standardNormals J).map (fun w => Real.sqrt |t-s| • w)) →
      let B := weightedPath R f U
      (∀ (u : Cell d) (s t : ℝ), 0≤s → 0≤t → P.map (fun z => ⟪u,B t z-B s z⟫_ℝ)=
        gaussianReal 0 (⟨|t-s|,abs_nonneg _⟩*horizonForm T ν G.root N u)) ∧
      ∃ τ : Measure ((S × W) × Ω), IsProbabilityMeasure τ ∧
        MeasurePreserving (fun z => z.1.2) τ (words ν m) ∧ MeasurePreserving Prod.snd τ P ∧
        ∀ i : I, τ.real {z | ∃ t∈Icc (0:ℝ) (m:ℝ),
          (m:ℝ)^(0.49:ℝ)<‖proposalPath T i z.1.2 t-(B t z.2-B 0 z.2)‖} ≤ (m:ℝ)^(-15:ℝ) := by
  obtain ⟨m₀,couple⟩ := proposalBrownianCoupling G
  refine ⟨m₀,?_⟩
  intro m hm a ha weak N mN splice ν k h J R f S W Ω _ _ _ P _ U cont obs ind law B
  haveI : IsProbabilityMeasure R := inferInstanceAs (IsProbabilityMeasure (words (tickLaw I L a ha) N))
  have specs := brownianFromStandard R f P U obs cont law
  exact ⟨specs.2.2.1,couple m hm a ha weak N mN splice Ω P B specs.1 specs.2.1 (specs.2.2.2 k h ind) specs.2.2.1⟩

end ORRW.Theorem11.Coupling

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal NNReal BigOperators InnerProductSpace
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization GridCoupling

/-- Independence of the increments on every finite deterministic partition
of nonnegative time. Repeated times are allowed. -/
def IndependentIncrements {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [Sub E]
    (P : Measure Ω) (U : ℝ → Ω → E) : Prop :=
  ∀ (n : ℕ) (t : ℕ → ℝ), Monotone t → 0≤t 0 →
    iIndepFun (fun (j : Fin n) (z : Ω) => U (t (j.val+1)) z-U (t j.val) z) P

theorem liftIndependence {Ω A E : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace E]
    {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure A} [IsProbabilityMeasure Q]
    {g : Ω → A} (mp : MeasurePreserving g P Q) (X : Fin n → A → E) (mx : ∀ i, Measurable (X i))
    (ind : iIndepFun X Q) : iIndepFun (fun i z => X i (g z)) P := by
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => ((mx i).comp mp.measurable).aemeasurable)).2
  have tuple := projectionLawOnCoupling mp (fun z i => X i z) (measurable_pi_lambda _ mx)
  have cols (i : Fin n) := projectionLawOnCoupling mp (X i) (mx i)
  refine tuple.trans (((iIndepFun_iff_map_fun_eq_pi_map (fun i => (mx i).aemeasurable)).1 ind).trans ?_)
  exact congrArg Measure.pi (funext (fun i => (cols i).symm))

/-- Coupling with a Brownian path started at the origin. Lean verifies its
continuity, all scalar Gaussian increment laws and independent increments on
arbitrary finite partitions under the constructed joint measure itself. -/
theorem coupledBrownianPath {d : ℕ} {I L F : Type*} [Fintype I] [Fintype L] [Nonempty L] [Fintype F]
    [MeasurableSpace L] [MeasurableSingletonClass L] {T : Table (Cell d) I L} (G : Geometry F T) :
    ∃ m₀ : ℕ, ∀ m≥m₀, ∀ a ha, 2⁻¹≤a → ∀ N, m≤N → Splices T (tickLaw I L a ha) N →
    let ν := tickLaw I L a ha
    let k := gridCount m
    let J := Fin N → Rows I L
    let R := words ν N
    let f := centeredWord T ν G.root N
    let S := Fin k → Cell d × Cell d
    let W := Fin m → Rows I L
    ∀ (Ω : Type*) [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (U : ℝ → Ω → J → ℝ), (∀ z, U 0 z=0) → (∀ z i, Continuous (fun t => U t z i)) →
      (∀ t, Measurable (U t)) → IndependentIncrements P U →
      (∀ s t : ℝ, 0≤s → 0≤t → P.map (fun z => U t z-U s z)=(standardNormals J).map (fun w => Real.sqrt |t-s| • w)) →
      ∃ τ : Measure ((S × W) × Ω),
        let B := fun t (z : (S × W) × Ω) => weightedPath R f U t z.2
        IsProbabilityMeasure τ ∧ MeasurePreserving (fun z => z.1.2) τ (words ν m) ∧ MeasurePreserving Prod.snd τ P ∧
        (∀ z, B 0 z=0) ∧ (∀ z, Continuous (fun t => B t z)) ∧ (∀ t, Measurable (B t)) ∧ IndependentIncrements τ B ∧
        (∀ (u : Cell d) (s t : ℝ), 0≤s → 0≤t → τ.map (fun z => ⟪u,B t z-B s z⟫_ℝ)=
          gaussianReal 0 (⟨|t-s|,abs_nonneg _⟩*horizonForm T ν G.root N u)) ∧
        ∀ i : I, τ.real {z | ∃ t∈Icc (0:ℝ) (m:ℝ), (m:ℝ)^(0.49:ℝ)<‖proposalPath T i z.1.2 t-B t z‖} ≤ (m:ℝ)^(-15:ℝ) := by
  obtain ⟨m₀,couple⟩ := proposalCouplingFromStandard G
  refine ⟨m₀,?_⟩
  intro m hm a ha weak N mN splice ν k J R f S W Ω _ _ _ P _ U zero cont obs independent law
  let h := k*(m/k^2)
  let F := weightedPath R f U
  haveI : IsProbabilityMeasure R := inferInstanceAs (IsProbabilityMeasure (words (tickLaw I L a ha) N))
  have scaled : iIndepFun (fun (j : Fin k) (z : Ω) => (Real.sqrt (h:ℝ))⁻¹ • (U ((j:ℝ)*h+h) z-U ((j:ℝ)*h) z)) P := by
    let t (p : ℕ) := (p:ℝ)*h
    have mono : Monotone t := fun i j le => mul_le_mul_of_nonneg_right (by exact_mod_cast le) (Nat.cast_nonneg _)
    have rows := independent k t mono (by simp [t])
    have sc := rows.comp (fun _ x => (Real.sqrt (h:ℝ))⁻¹ • x) (fun _ => measurable_const.smul measurable_id)
    simpa only [Function.comp_apply,t,Nat.cast_add,Nat.cast_one,add_mul,one_mul] using sc
  obtain ⟨gauss,τ,prob,q,r,tail⟩ := couple m hm a ha weak N mN splice Ω P U cont obs scaled law
  letI : IsProbabilityMeasure τ := prob
  have specs := brownianFromStandard R f P U obs cont law
  have atZero (z : Ω) : F 0 z=0 := by simp only [F,weightedPath,zero,gaussianCopy,Pi.zero_apply,mul_zero,zero_smul,Finset.sum_const_zero]
  refine ⟨τ,prob,q,r,fun z => atZero z.2,fun z => specs.1 z.2,fun t => (specs.2.1 t).comp r.measurable,?_,?_,?_⟩
  · intro n t mono non
    let X := fun (j : Fin n) (z : Ω) => F (t (j.val+1)) z-F (t j.val) z
    have ind : iIndepFun X P := by
      have a := (independent n t mono non).comp (fun _ => gaussianCopy R f) (fun _ => measurableCopy ..)
      change iIndepFun (fun (j : Fin n) (z : Ω) => gaussianCopy R f (U (t (j.val+1)) z-U (t j.val) z)) P at a
      simpa only [copySub,X,F,weightedPath] using a
    exact liftIndependence r X (fun j => (specs.2.1 _).sub (specs.2.1 _)) ind
  · intro u s t hs ht
    exact (projectionLawOnCoupling r (fun z => ⟪u,F t z-F s z⟫_ℝ)
      ((continuous_const.inner continuous_id).measurable.comp ((specs.2.1 t).sub (specs.2.1 s)))).trans (gauss u s t hs ht)
  · intro i
    have result := tail i
    change τ.real {z | ∃ t∈Icc (0:ℝ) (m:ℝ), (m:ℝ)^(0.49:ℝ)<‖proposalPath T i z.1.2 t-(F t z.2-F 0 z.2)‖} ≤ _ at result
    simpa only [atZero,sub_zero] using result

end ORRW.Theorem11.Coupling

namespace ORRW.Theorem11.Coupling
#print axioms gridScaleBudget
#print axioms proposalBrownianCoupling
#print axioms brownianFromStandard
#print axioms proposalCouplingFromStandard
#print axioms coupledBrownianPath
end ORRW.Theorem11.Coupling
