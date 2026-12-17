import VisitCap

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
namespace ORRW.Theorem11.Coupling

open ProposalArrays PathMaximum

/-- Counts include tick zero and exclude the stopping tick. -/
noncomputable def greenCount {Ω : Type*} (hit : Ω → ℕ → Prop)
    (stop : Ω → ℕ) (w : Ω) : ℝ := (capVisits (hit w) (stop w)).card

theorem greenCount_mono {Ω : Type*} (hit : Ω → ℕ → Prop) (u v : Ω → ℕ)
    (w : Ω) (le : u w≤v w) : greenCount hit u w≤greenCount hit v w := by
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro t h
  obtain ⟨lo,yes⟩ := (capVisits_mem _ _ _).mp h
  exact (capVisits_mem _ _ _).mpr ⟨lo.trans_le le,yes⟩

theorem greenCount_le {Ω : Type*} (hit : Ω → ℕ → Prop) (stop : Ω → ℕ)
    (w : Ω) : greenCount hit stop w≤stop w := by
  classical
  apply Nat.cast_le.mpr
  exact (Finset.card_le_card (Finset.filter_subset (hit w) (Finset.range (stop w)))).trans_eq
    (Finset.card_range _)

theorem greenCount_zero {Ω : Type*} (hit : Ω → ℕ → Prop) (stop : Ω → ℕ)
    (w : Ω) (none : ¬∃ t<stop w, hit w t) : greenCount hit stop w=0 := by
  have empty : capVisits (hit w) (stop w)=∅ := by
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro t ht
    obtain ⟨before,yes⟩ := (capVisits_mem _ _ _).mp ht
    exact none ⟨t,before,yes⟩
  simp [greenCount,empty]

/-- The extra visits between two ordered stops are charged only on the
event that the stops differ. -/
theorem greenCount_increment {Ω : Type*} (hit : Ω → ℕ → Prop) (u v : Ω → ℕ)
    (K : ℝ) (ordered : ∀ w, u w≤v w) (cap : ∀ w, greenCount hit v w≤K)
    (w : Ω) :
    greenCount hit v w-greenCount hit u w≤({z | u z<v z} : Set Ω).indicator (fun _ => K) w := by
  classical
  by_cases h : u w<v w
  · rw [indicator_of_mem (show w ∈ {z | u z<v z} from h)]
    have hn : 0≤greenCount hit u w := Nat.cast_nonneg _
    linarith only [hn,cap w]
  · rw [indicator_of_not_mem (show w ∉ {z | u z<v z} from h)]
    have eq : u w=v w := le_antisymm (ordered w) (le_of_not_gt h)
    simp [greenCount,eq]

private theorem greenIntegral_indicator {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) (E : Set Ω) (K : ℝ) :
    (∫ w, E.indicator (fun _ => K) w ∂μ)=K*μ.real E := by
  rw [integral_indicator_const K (Set.to_countable E).measurableSet,smul_eq_mul,mul_comm]

private theorem greenIntegral_increment {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hit : Ω → ℕ → Prop) (u v : Ω → ℕ) (K : ℝ)
    (ordered : ∀ w, u w≤v w) (cap : ∀ w, greenCount hit v w≤K) :
    (∫ w, greenCount hit v w ∂μ) ≤ (∫ w, greenCount hit u w ∂μ)+K*μ.real {z | u z<v z} := by
  have h := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite
    (greenCount_increment hit u v K ordered cap)
  rw [integral_sub Integrable.of_finite Integrable.of_finite,greenIntegral_indicator] at h
  linarith only [h]

private theorem greenIntegral_initial {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (hit : Ω → ℕ → Prop)
    (stop : Ω → ℕ) (K : ℝ) (cap : ∀ w, greenCount hit stop w≤K) :
    (∫ w, greenCount hit stop w ∂μ)≤K*μ.real {w | ∃ t<stop w, hit w t} := by
  classical
  let E := {w | ∃ t<stop w, hit w t}
  have bound (w) : greenCount hit stop w≤E.indicator (fun _ => K) w := by
    by_cases h : w∈E
    · rw [indicator_of_mem h]
      exact cap w
    · rw [indicator_of_not_mem h,greenCount_zero hit stop w h]
  exact (integral_mono Integrable.of_finite Integrable.of_finite bound).trans_eq
    (greenIntegral_indicator μ E K)

/-- Summing visit indicators through tick n is the integral of the full
count. This identifies the output of the telescope with the Green sum. -/
theorem greenIntegral_full {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hit : Ω → ℕ → Prop) (n : ℕ) :
    (∫ w, greenCount hit (fun _ => n+1) w ∂μ) =
      ∑ t ∈ Finset.range (n+1), μ.real {w | hit w t} := by
  classical
  have count (w) : greenCount hit (fun _ => n+1) w =
      ∑ t ∈ Finset.range (n+1), ({v | hit v t} : Set Ω).indicator (fun _ => (1:ℝ)) w := by
    unfold greenCount capVisits
    rw [Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sum_filter]
    simp only [Nat.cast_one,Set.indicator,Set.mem_setOf_eq]
  simp_rw [count]
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  simp only [greenIntegral_indicator,one_mul]

/-- Integrate the finite telescope. Both endpoint errors are overtly
retained, and the global stop is counted strictly before killing. -/
theorem greenTelescope {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (hit : Ω → ℕ → Prop)
    (stop : ℕ → Ω → ℕ) (γ : Ω → ℕ) (m : ℕ → ℕ) (n L : ℕ)
    (ordered : ∀ j<L, ∀ w, stop j w≤stop (j+1) w)
    (localCap : ∀ j≤L, ∀ w, greenCount hit (stop j) w≤m j)
    (endLocal : ∀ w, stop L w≤γ w) (endGlobal : ∀ w, γ w≤n+1) :
    (∑ t ∈ Finset.range (n+1), μ.real {w | hit w t}) ≤
      (m 0:ℝ)*μ.real {w | ∃ t<stop 0 w, hit w t}+
      (∑ j ∈ Finset.range L, (m (j+1):ℝ)*μ.real {w | stop j w<stop (j+1) w})+
      (n+1:ℝ)*μ.real {w | stop L w<γ w}+
      (n+1:ℝ)*μ.real {w | γ w≤n} := by
  rw [← greenIntegral_full μ hit n]
  let A := (m 0:ℝ)*μ.real {w | ∃ t<stop 0 w, hit w t}
  let B := fun j => (m (j+1):ℝ)*μ.real {w | stop j w<stop (j+1) w}
  have iter (l) (hl : l≤L) : (∫ w, greenCount hit (stop l) w ∂μ)≤A+∑ j ∈ Finset.range l, B j := by
    induction l with
    | zero =>
      simpa [A] using greenIntegral_initial μ hit (stop 0) (m 0)
        (localCap 0 (Nat.zero_le L))
    | succ j ih =>
      have h := greenIntegral_increment μ hit (stop j) (stop (j+1)) (m (j+1))
        (ordered j (by omega)) (localCap (j+1) hl)
      change (∫ w, greenCount hit (stop (j+1)) w ∂μ) ≤
        (∫ w, greenCount hit (stop j) w ∂μ)+B j at h
      rw [Finset.sum_range_succ,← add_assoc]
      exact h.trans (add_le_add_right (ih (by omega)) _)
  have last := greenIntegral_increment μ hit (stop L) γ (n+1:ℝ) endLocal
    (fun w => (greenCount_le hit γ w).trans (by exact_mod_cast endGlobal w))
  have global := greenIntegral_increment μ hit γ (fun _ => n+1) (n+1:ℝ) endGlobal
    (fun w => by simpa using greenCount_le hit (fun _ => n+1) w)
  have event : {z | γ z < (fun _ => n+1) z}={w | γ w≤n} := by
    ext w
    exact Nat.lt_succ_iff
  rw [event] at global
  exact global.trans (add_le_add_right (last.trans (add_le_add_right (iter L le_rfl) _)) _)


/-- The top level in the manuscript, with the usual convention at n=0. -/
noncomputable def greenTopLevel (n : ℕ) : ℕ := Nat.log 2 ⌊(n:ℝ)^(0.15:ℝ)⌋₊

def greenScale (b j : ℕ) : ℕ := 2^(b+j)

noncomputable def greenCap (A : ℝ) (k : ℕ) : ℕ := ⌈A*(k:ℝ)^2*Real.log k⌉₊

theorem greenScale_succ (b j : ℕ) : greenScale b (j+1)=2*greenScale b j := by
  change 2^((b+j)+1)=2*2^(b+j)
  rw [pow_succ,Nat.mul_comm]

theorem greenScale_pos (b j : ℕ) : 0<greenScale b j := by
  unfold greenScale
  positivity

theorem greenTopLevel_spec (n : ℕ) (hn : 1≤n) :
    ((2^greenTopLevel n : ℕ):ℝ)≤(n:ℝ)^(0.15:ℝ) ∧
    (n:ℝ)^(0.15:ℝ)<2*((2^greenTopLevel n : ℕ):ℝ) := by
  let z := (n:ℝ)^(0.15:ℝ)
  let f := ⌊z⌋₊
  have h1 : (1:ℝ)≤z := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have fpos : 1≤f := Nat.floor_pos.mpr h1
  have lo := Nat.pow_log_le_self 2 (by omega : f≠0)
  have hi := Nat.lt_pow_succ_log_self (show 1<2 by decide) f
  have add : f+1≤2^(Nat.log 2 f +1) := hi
  change ((2^Nat.log 2 f : ℕ):ℝ)≤z ∧ z<2*((2^Nat.log 2 f : ℕ):ℝ)
  constructor
  · exact (show ((2^Nat.log 2 f : ℕ):ℝ)≤f by exact_mod_cast lo).trans
      (Nat.floor_le (zero_le_one.trans h1))
  · have upper : (f:ℝ)+1≤((2^(Nat.log 2 f+1) : ℕ):ℝ) := by exact_mod_cast add
    rw [pow_succ,Nat.cast_mul,Nat.cast_ofNat,mul_comm] at upper
    exact (Nat.lt_floor_add_one z).trans_le upper

private theorem greenTopLevel_linear (n : ℕ) (hn : 1≤n) :
    (n:ℝ)≤(2*((2^greenTopLevel n : ℕ):ℝ))^7 := by
  have nn : (1:ℝ)≤n := by exact_mod_cast hn
  calc
    _ ≤ (n:ℝ)^((0.15:ℝ)*7) := by
      nth_rw 1 [← Real.rpow_one (n:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le nn (by norm_num)
    _ = ((n:ℝ)^(0.15:ℝ))^7 := by rw [Real.rpow_mul (by positivity),show (7:ℝ)=(7:ℕ) by norm_num,Real.rpow_natCast]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (greenTopLevel_spec n hn).2.le 7

theorem greenTopRemainder (n : ℕ) (hn : 1≤n) :
    ((n:ℝ)+1)/(((2^greenTopLevel n : ℕ):ℝ)^98)≤256 := by
  let J := ((2^greenTopLevel n : ℕ):ℝ)
  have J1 : 1≤J := by
    change (1:ℝ)≤((2^greenTopLevel n : ℕ):ℝ)
    exact_mod_cast (Nat.succ_le_of_lt (show 0<(2:ℕ)^greenTopLevel n by positivity))
  have n1 : (1:ℝ)≤n := by exact_mod_cast hn
  have lin : (n:ℝ)≤(2*J)^7 := greenTopLevel_linear n hn
  have size : J^7≤J^98 := pow_le_pow_right₀ J1 (by decide)
  rw [mul_pow] at lin
  norm_num at lin
  apply (div_le_iff₀ (by positivity : 0<J^98)).2
  linarith only [lin,n1,size]

/-- Both excluded ranges of n in the manuscript admit a fixed bound
depending only on the starting dyadic level. -/
theorem greenSmallHorizon (n b : ℕ)
    (small : greenTopLevel n<b ∨ n≤100*(2^greenTopLevel n)^2) :
    (n:ℝ)≤max 10000 ((2*(greenScale b 0:ℝ))^7) := by
  by_cases hn : 1≤n
  · have n1 : (1:ℝ)≤n := by exact_mod_cast hn
    rcases small with low | short
    · refine (greenTopLevel_linear n hn).trans ?_
      have bound : ((2^greenTopLevel n:ℕ):ℝ)≤((greenScale b 0:ℕ):ℝ) := by
        exact_mod_cast (pow_le_pow_right₀ (show 1≤(2:ℕ) by decide)
          (show greenTopLevel n≤b+0 by omega))
      exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left bound (by norm_num)) 7).trans
        (le_max_right ..)
    · let u := Real.sqrt (n:ℝ)
      have h : (n:ℝ)≤100*((2^greenTopLevel n:ℕ):ℝ)^2 := by exact_mod_cast short
      have square : ((2^greenTopLevel n:ℕ):ℝ)^2≤u := by
        calc
          _ ≤ ((n:ℝ)^(0.15:ℝ))^2 := pow_le_pow_left₀ (by positivity) (greenTopLevel_spec n hn).1 2
          _ = (n:ℝ)^(0.3:ℝ) := by
            rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
            norm_num
          _ ≤ _ := by
            rw [show u=Real.sqrt (n:ℝ) from rfl,Real.sqrt_eq_rpow]
            exact Real.rpow_le_rpow_of_exponent_le n1 (by norm_num)
      have pos : 0<u := Real.sqrt_pos_of_pos (by linarith)
      have u2 : u^2=(n:ℝ) := Real.sq_sqrt (by positivity)
      have prod : u*u≤100*u := by
        have b := mul_le_mul_of_nonneg_left square (by norm_num : (0:ℝ)≤100)
        nlinarith only [h,b,u2]
      have ub : u≤100 := le_of_mul_le_mul_right prod pos
      have sq := pow_le_pow_left₀ pos.le ub 2
      rw [u2] at sq
      exact (show (n:ℝ)≤10000 by linarith only [sq]).trans (le_max_left ..)
  · have nz : n=0 := by omega
    rw [nz,Nat.cast_zero]
    exact (by norm_num : (0:ℝ)≤10000).trans (le_max_left ..)

theorem greenCap_upper (A : ℝ) (A0 : 0≤A) (k : ℕ) (kp : 0<k) :
    (greenCap A k:ℝ)≤(A+1)*(k:ℝ)^3 := by
  have k1 : (1:ℝ)≤k := by exact_mod_cast kp
  have kr : (0:ℝ)<k := zero_lt_one.trans_le k1
  have logNonneg : 0≤Real.log (k:ℝ) := Real.log_nonneg k1
  have ceil := Nat.ceil_lt_add_one (a := A*(k:ℝ)^2*Real.log k) (by positivity)
  have logLe : Real.log (k:ℝ)≤k := (Real.log_le_sub_one_of_pos kr).trans (by linarith)
  have product := mul_le_mul_of_nonneg_left logLe (show 0≤A*(k:ℝ)^2 by positivity)
  have powOne := pow_le_pow_right₀ k1 (show 0≤(3:ℕ) by omega)
  unfold greenCap
  norm_num at powOne
  linarith only [ceil,product,powOne]

theorem greenCapSeries (A : ℝ) (A0 : 0≤A) (b L : ℕ) :
    (∑ j ∈ Finset.range L, (greenCap A (greenScale b (j+1)):ℝ)/
      ((greenScale b j:ℝ)^98))≤16*(A+1) := by
  have per (j : ℕ) :
      (greenCap A (greenScale b (j+1)):ℝ)/((greenScale b j:ℝ)^98) ≤
        8*(A+1)*(1/2:ℝ)^j := by
    let k := (greenScale b j:ℝ)
    have k1 : 1≤k := by
      change (1:ℝ)≤(greenScale b j:ℝ)
      exact_mod_cast (Nat.succ_le_of_lt (greenScale_pos b j))
    have kp : 0<k := zero_lt_one.trans_le k1
    have cast : (greenScale b (j+1):ℝ)=2*k := by rw [greenScale_succ,Nat.cast_mul,Nat.cast_ofNat]
    have cap := greenCap_upper A A0 (greenScale b (j+1)) (greenScale_pos ..)
    rw [cast] at cap
    have base : (2:ℝ)^j≤k := by
      have h : (2:ℕ)^j≤greenScale b j :=
        pow_le_pow_right₀ (by decide : 1≤(2:ℕ)) (by omega : j≤b+j)
      change (2:ℝ)^j≤(greenScale b j:ℝ)
      exact_mod_cast h
    have high : k^1≤k^95 := pow_le_pow_right₀ k1 (show 1≤(95:ℕ) by decide)
    have low : (2:ℝ)^j≤k^95 := base.trans (by simpa only [pow_one] using high)
    calc
      _ ≤ (A+1)*(2*k)^3/k^98 := div_le_div_of_nonneg_right cap (by positivity)
      _ = 8*(A+1)/k^95 := by field_simp; ring
      _ ≤ 8*(A+1)/(2:ℝ)^j := div_le_div_of_nonneg_left (by positivity) (by positivity) low
      _ = _ := by simp only [div_pow,one_pow,div_eq_mul_inv,one_mul,inv_pow]
  have sum := Finset.sum_le_sum (s := Finset.range L) (fun j _ => per j)
  rw [← Finset.mul_sum] at sum
  have geom : (∑ j ∈ Finset.range L, (1/2:ℝ)^j)≤2 := by
    rw [geom_sum_eq (by norm_num : (1/2:ℝ)≠1)]
    have h : 0≤(1/2:ℝ)^L := by positivity
    have eq : ((1/2:ℝ)^L-1)/(1/2-1)=2-2*(1/2:ℝ)^L := by ring
    rw [eq]
    linarith only [h]
  exact sum.trans ((mul_le_mul_of_nonneg_left geom (by positivity)).trans_eq (by ring))

/-- The error of the global splice stop is summable even after
multiplication by the number of available proposal ticks. -/
theorem greenGlobalRemainder (n : ℕ) (hn : 1≤n) (J R : ℝ)
    (J0 : 0≤J) (R0 : 0≤R) (reach : R≤J*n) :
    ((n:ℝ)+1)*(((n:ℝ)+1)/(n:ℝ)^200)≤4*(1+J)^2/(1+R)^2 := by
  have n1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hp : (0:ℝ)<n := zero_lt_one.trans_le n1
  have hD : 0<(1+R)^2 := by positivity
  have diff : 1+R≤(1+J)*(n:ℝ) := by linarith only [reach,n1]
  have hD2 := pow_le_pow_left₀ (by positivity : 0≤1+R) diff 2
  have num := pow_le_pow_left₀ (by positivity : 0≤(n:ℝ)+1)
    (show (n:ℝ)+1≤2*n by linarith only [n1]) 2
  have den : (n:ℝ)^4≤(n:ℝ)^200 := pow_le_pow_right₀ n1 (by decide)
  apply (le_div_iff₀ hD).2
  calc
    _ = (((n:ℝ)+1)^2*(1+R)^2)/(n:ℝ)^200 := by ring
    _ ≤ ((2*(n:ℝ))^2*((1+J)*(n:ℝ))^2)/(n:ℝ)^200 := by
      exact div_le_div_of_nonneg_right (mul_le_mul num hD2 (by positivity) (by positivity)) (by positivity)
    _ = (4*(1+J)^2*(n:ℝ)^4)/(n:ℝ)^200 := by ring
    _ ≤ (4*(1+J)^2*(n:ℝ)^200)/(n:ℝ)^200 := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left den (by positivity)) (by positivity)
    _ = _ := mul_div_cancel_right₀ _ (pow_ne_zero _ hp.ne')


/-- The finite active set for the stop at the j-th dyadic scale.
The empty set after the last scale leaves just the global splice stop. -/
def greenActive (b L j : ℕ) : Finset ℕ := (Finset.Icc j L).image (greenScale b)

theorem greenActive_mem (b L j k : ℕ) :
    k∈greenActive b L j ↔ ∃ l, (j≤l ∧ l≤L) ∧ greenScale b l=k := by
  simp [greenActive]

theorem greenActive_current (b L j : ℕ) (hj : j≤L) : greenScale b j∈greenActive b L j :=
  (greenActive_mem b L j _).2 ⟨j,⟨le_rfl,hj⟩,rfl⟩

theorem greenActive_closed (b L : ℕ) : greenActive b L (L+1)=∅ := by
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro k hk
  obtain ⟨j,⟨lo,hi⟩,_⟩ := (greenActive_mem _ _ _ _).1 hk
  omega

theorem greenActive_erase (b L j : ℕ) :
    greenActive b L (j+1)=(greenActive b L j).erase (greenScale b j) := by
  classical
  have inj : Function.Injective (greenScale b) := by
    intro u v eq
    have eq' : b+u=b+v := Nat.pow_right_injective (by decide : 2≤(2:ℕ)) eq
    omega
  ext k
  rw [Finset.mem_erase,greenActive_mem,greenActive_mem]
  constructor
  · rintro ⟨l,⟨lo,hi⟩,eq⟩
    refine ⟨?_,⟨l,⟨by omega,hi⟩,eq⟩⟩
    intro he
    have el : l=j := inj (eq.trans he)
    omega
  · rintro ⟨ne,l,⟨lo,hi⟩,eq⟩
    exact ⟨l,⟨Nat.lt_of_le_of_ne lo (fun h => ne (h ▸ eq.symm)),hi⟩,eq⟩

theorem greenControllerStop_mono (n : ℕ) {A B : Finset ℕ} (sub : B⊆A)
    (splice : ℕ → Prop) (cap failure : ℕ → ℕ → Prop) :
    radialControllerStop n A splice cap failure≤radialControllerStop n B splice cap failure := by
  by_contra! after
  have early := (radialControllerStop_min n A splice cap failure _).1 after
  have hb : radialControllerStop n B splice cap failure<
      radialControllerStop n B splice cap failure :=
    (radialControllerStop_min n B splice cap failure _).2
      ⟨early.1,fun k hk => early.2 k (sub hk)⟩
  exact (lt_irrefl _ hb)

/-- The kth cap is a bound on visits to x strictly before sigma_k,
whether the actual stop was triggered by that cap or by another test. -/
theorem greenControllerCount {d : ℕ} {I L : Type*} (T : Table (Cell d) I L)
    (i : I) (x : Cell d) (n : ℕ) (active : Finset ℕ) (cap : ℕ → ℕ)
    (failure : ℕ → List (Rows I L) → Prop) {M : ℕ} (w : Fin M → Rows I L)
    (k : ℕ) (activeK : k∈active) :
    greenCount (fun z t => pos T i (List.ofFn z) t=x)
      (proposalSigma T i x n active cap failure) w≤cap k := by
  classical
  let X := fun t => ‖pos T i (List.ofFn w) t-x‖
  let visit := fun t => X t≤(k:ℝ)
  let s := proposalSigma T i x n active cap failure w
  have subset : capVisits (fun t => pos T i (List.ofFn w) t=x) s ⊆ capVisits visit s := by
    intro t ht
    obtain ⟨lo,hit⟩ := (capVisits_mem _ _ _).mp ht
    apply (capVisits_mem _ _ _).mpr
    exact ⟨lo,by simp [visit,X,hit]⟩
  apply Nat.cast_le.mpr
  refine (Finset.card_le_card subset).trans ?_
  by_cases live : 0<s
  · let t := s-1
    have lt : t<s := by omega
    have next : t+1=s := by omega
    have ht := ((radialControllerStop_min n active _ _ _ t).1 (show t<s from lt)).2 k activeK
    have no := (firstRecordTick_spec
      (fun u => cap k≤radialVisitCount X k u ∨ failure k ((List.ofFn w).take u)) (n+1)).2.1 t ht
    have count : (capVisits visit s).card=radialVisitCount X k t := by
      simp only [capVisits,radialVisitCount,visit,next]
    rw [count]
    exact (lt_of_not_ge (fun h => no (Or.inl h))).le
  · have eq : s=0 := by omega
    simp [eq,capVisits]

/-- Sum the finite-horizon bounds after factoring out (1+R)^(-2).
The dyadic series and both horizon-dependent remainders are uniform. -/
theorem greenTelescopeUniform {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hit : Ω → ℕ → Prop) (σ : ℕ → Ω → ℕ) (γ : Ω → ℕ) (n b L : ℕ)
    (hn : 1≤n) (top : b+L=greenTopLevel n)
    (A C J R : ℝ) (A0 : 0≤A) (C0 : 0≤C) (J0 : 0≤J) (R0 : 0≤R) (reach : R≤J*n)
    (ordered : ∀ j<L, ∀ w, σ j w≤σ (j+1) w)
    (localCap : ∀ j≤L, ∀ w, greenCount hit (σ j) w≤greenCap A (greenScale b j))
    (last : ∀ w, σ L w≤γ w) (endGlobal : ∀ w, γ w≤n+1)
    (first : μ.real {w | ∃ t<σ 0 w, hit w t}≤C*(greenScale b 0:ℝ)^2/(1+R)^2)
    (scale : ∀ j<L, μ.real {w | σ j w<σ (j+1) w}≤
      C/((greenScale b j:ℝ)^98)/(1+R)^2)
    (terminal : μ.real {w | σ L w<γ w}≤C/((greenScale b L:ℝ)^98)/(1+R)^2)
    (splice : μ.real {w | γ w≤n}≤((n:ℝ)+1)/(n:ℝ)^200) :
    (∑ t ∈ Finset.range (n+1), μ.real {w | hit w t}) ≤
      (C*((greenCap A (greenScale b 0):ℝ)*(greenScale b 0:ℝ)^2+16*(A+1)+256)+4*(1+J)^2)/
        (1+R)^2 := by
  let m := fun j => greenCap A (greenScale b j)
  let D := (1+R)^2
  have dPos : 0<D := by dsimp [D]; positivity
  have cPos : 0≤C/D := div_nonneg C0 dPos.le
  have hitBound := greenTelescope μ hit σ γ m n L ordered localCap last endGlobal
  have b0 := mul_le_mul_of_nonneg_left first (Nat.cast_nonneg (m 0) : (0:ℝ)≤(m 0:ℝ))
  have per j (hj : j∈Finset.range L) :
      (m (j+1):ℝ)*μ.real {w | σ j w<σ (j+1) w} ≤
        (C/D)*((m (j+1):ℝ)/(greenScale b j:ℝ)^98) := by
    have h := mul_le_mul_of_nonneg_left (scale j (Finset.mem_range.mp hj))
        (Nat.cast_nonneg (m (j+1)) : (0:ℝ)≤(m (j+1):ℝ))
    exact h.trans_eq (by dsimp only [D]; ring)
  have sum := Finset.sum_le_sum per
  rw [← Finset.mul_sum] at sum
  have finiteSum := sum.trans (mul_le_mul_of_nonneg_left (greenCapSeries A A0 b L) cPos)
  have top' : greenScale b L=2^greenTopLevel n := by unfold greenScale; rw [top]
  have tail : ((n:ℝ)+1)*μ.real {w | σ L w<γ w}≤(C/D)*256 := by
    have h := mul_le_mul_of_nonneg_left terminal (by positivity : 0≤(n:ℝ)+1)
    refine h.trans ?_
    have h' := mul_le_mul_of_nonneg_left (greenTopRemainder n hn) cPos
    rw [← top'] at h'
    exact (by dsimp only [D]; ring :
      ((n:ℝ)+1)*(C/(greenScale b L:ℝ)^98/(1+R)^2) =
        (C/D)*(((n:ℝ)+1)/(greenScale b L:ℝ)^98)).le.trans h'
  have lastBound := (mul_le_mul_of_nonneg_left splice (by positivity : 0≤(n:ℝ)+1)).trans
    (greenGlobalRemainder n hn J R J0 R0 reach)
  refine hitBound.trans ?_
  calc
    _ ≤ (m 0:ℝ)*(C*(greenScale b 0:ℝ)^2/(1+R)^2) +
        (C/D)*(16*(A+1))+(C/D)*256+4*(1+J)^2/(1+R)^2 :=
      add_le_add (add_le_add (add_le_add b0 finiteSum) tail) lastBound
    _ = _ := by dsimp only [m,D]; ring


/-- Proposal-clock finite-horizon Green sum on the original word. -/
noncomputable def proposalGreenSum {d : ℕ} {I L : Type*}
    [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]
    (T : Table (Cell d) I L) (i : I) (x : Cell d) (n M : ℕ) (a : ℝ≥0∞) (ha : a≤1) : ℝ :=
  ∑ t ∈ Finset.range (n+1), (words (tickLaw I L a ha) M).real {w | pos T i (List.ofFn w) t=x}

theorem proposalGreenSum_trivial {d : ℕ} {I L : Type*}
    [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]
    (T : Table (Cell d) I L) (i : I) (x : Cell d) (n M : ℕ) (a : ℝ≥0∞) (ha : a≤1) :
    proposalGreenSum T i x n M a ha≤(n:ℝ)+1 := by
  classical
  unfold proposalGreenSum
  calc
    _ ≤ ∑ _ ∈ Finset.range (n+1), (1:ℝ) :=
      Finset.sum_le_sum (fun _ _ => measureReal_le_one)
    _ = _ := by simp

theorem proposalGreenSum_unreachable {d : ℕ} {I L : Type*}
    [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]
    (T : Table (Cell d) I L) (i : I) (x : Cell d) (n M : ℕ) (a : ℝ≥0∞) (ha : a≤1)
    (J : ℝ) (J0 : 0≤J) (edge : ∀ i l z s, T i l=some (z,s) → ‖z‖≤J) (far : J*n<‖x‖) :
    proposalGreenSum T i x n M a ha=0 := by
  classical
  unfold proposalGreenSum
  apply Finset.sum_eq_zero
  intro t ht
  have before : t≤n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have empty : {w : Fin M → Rows I L | pos T i (List.ofFn w) t=x}=∅ := by
    ext w
    simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
    intro hit
    have bound := runRange T J J0 edge (0,i,∅) ((List.ofFn w).take t)
    have length : ((List.ofFn w).take t).length≤n := (List.length_take_le _ _).trans before
    have hh : ‖x‖≤J*((List.ofFn w).take t).length := by
      change ‖pos T i (List.ofFn w) t‖≤‖(0:Cell d)‖+J*((List.ofFn w).take t).length at bound
      simpa only [hit,norm_zero,zero_add] using bound
    exact not_le_of_gt far (hh.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast length) J0))
  simp [empty]

/-- The local stop comparison from the cap module yields the per-scale
term after inserting the entrance probability. -/
theorem greenScaleStopComparison {d : ℕ} {I L : Type*}
    [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]
    (T : Table (Cell d) I L) (i : I) (x : Cell d) (n M k : ℕ) (a : ℝ≥0∞) (ha : a≤1)
    (active : Finset ℕ) (m : ℕ → ℕ) (failure : ℕ → List (Rows I L) → Prop)
    (C B : ℝ) (C0 : 0≤C) (kp : 0<k) :
    let μ := words (tickLaw I L a ha) M
    let σ := fun active (w : Fin M → Rows I L) => proposalSigma T i x n active m failure w
    let later := σ (active.erase k)
    let enter := {w | ∃ t, t<later w ∧ ‖pos T i (List.ofFn w) t-x‖≤4*(k:ℝ)}
    μ.real enter≤B*(k:ℝ)^2/(1+‖x‖)^2 →
    μ.real {w | m k≤(capVisits (fun t => ‖pos T i (List.ofFn w) t-x‖≤(k:ℝ)) (later w)).card} ≤
      (k:ℝ)^(-100:ℝ)*μ.real {w | ∃ t, t<later w ∧ ‖pos T i (List.ofFn w) t-x‖≤(k:ℝ)} →
    μ.real {w | ∃ t, t<later w ∧ failure k ((List.ofFn w).take t)}≤
      C*(k:ℝ)^(-100:ℝ)*μ.real enter →
    μ.real {w | σ active w<later w}≤((1+C)*B)/(k:ℝ)^98/(1+‖x‖)^2 := by
  intro μ σ later enter entrance exhaustion fail
  have h := proposalCapStopDifference T i x n M k a ha active m failure C
    (B*(k:ℝ)^2/(1+‖x‖)^2) entrance C0 exhaustion fail
  refine h.trans_eq ?_
  have pos : (0:ℝ)<k := by exact_mod_cast kp
  rw [show (-100:ℝ)=-(100:ℝ) by norm_num,Real.rpow_neg pos.le,
    show (100:ℝ)=(100:ℕ) by norm_num,Real.rpow_natCast]
  field_simp
  ring


/-- A discrepancy observed in the first t rows is witnessed by the
single cut in the full comparison at horizon n. -/
theorem greenSpliceFailure_cut {d : ℕ} {I L : Type*} (T : Table (Cell d) I L)
    (i : I) (n t : ℕ) (word : List (Rows I L)) (len : word.length=n) (tn : t≤n)
    (failure : radialSpliceFailure T i n (word.take t)) :
    ∃ j≤n, ¬SpliceOK T i (word.take j) (word.drop j) ((n:ℝ)^(0.06:ℝ)) := by
  obtain ⟨j,jt,exceeds⟩ := failure
  have l : (word.take t).length=t := by simp [len,tn]
  rw [l] at jt
  have cut : (word.take t).take j=word.take j := by rw [List.take_take,min_eq_left jt]
  let z := run T (0,i,∅) (word.take j)
  change ((n:ℝ)^(0.06:ℝ))<
    ‖pos T i (word.take t) (word.take t).length-
      (run T (0,i,∅) ((word.take t).take j)).1-
      pos T (run T (0,i,∅) ((word.take t).take j)).2.1 ((word.take t).drop j)
        ((word.take t).length-j)‖ at exceeds
  rw [cut,l] at exceeds
  have suffix : (word.take t).drop j=(word.drop j).take (t-j) := by rw [List.drop_take]
  have part : (word.take j)++((word.drop j).take (t-j))=word.take t := by
    rw [← List.take_add,Nat.add_sub_of_le jt]
  have full : pos T i (word.take t) t=(run T z ((word.drop j).take (t-j))).1 := by
    unfold pos
    rw [List.take_take,min_self,← part]
    simp only [run,List.foldl_append,z]
  have fresh : pos T z.2.1 ((word.take t).drop j) (t-j)=pos T z.2.1 (word.drop j) (t-j) := by
    rw [suffix,pos,pos,List.take_take,min_self]
  change ((n:ℝ)^(0.06:ℝ))<
    ‖pos T i (word.take t) t-z.1-pos T z.2.1 ((word.take t).drop j) (t-j)‖ at exceeds
  rw [full,fresh] at exceeds
  refine ⟨j,jt.trans tn,fun good => not_le_of_gt exceeds ?_⟩
  apply good
  simp only [List.length_drop,len]
  exact Nat.sub_le_sub_right tn j

/-- The global stop in the controller is controlled by the union over the
n+1 splice cuts. Reading a longer proposal word preserves the law of the
first n rows. -/
theorem greenGlobalStop_splice {d : ℕ} {I L : Type*}
    [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]
    (T : Table (Cell d) I L) (i : I) (x : Cell d) (n M : ℕ) (hn : 2≤n) (fit : n≤M)
    (a : ℝ≥0∞) (ha : a≤1) (cap : ℕ → ℕ) (failure : ℕ → List (Rows I L) → Prop)
    (splices : Splices T (tickLaw I L a ha) n) :
    let μ := words (tickLaw I L a ha) M
    let γ := proposalSigma T i x n ∅ cap failure
    μ.real {w | γ w≤n}≤((n:ℝ)+1)/(n:ℝ)^200 := by
  classical
  intro μ γ
  let read := proposalPrefix n fit (A := Rows I L)
  let E := fun c : Fin (n+1) => read ⁻¹' FullBad T i c.val n
  have preserve : MeasurePreserving read μ (words (tickLaw I L a ha) n) :=
    selectRows (tickLaw I L a ha) ⟨Fin.castLE fit,Fin.castLE_injective _⟩
  have inclusion : {w | γ w≤n} ⊆ ⋃ c, E c := by
    intro w h
    change γ w≤n at h
    have trigger := (firstRecordTick_spec
      (fun t => radialSpliceFailure T i n ((List.ofFn w).take t) ∨
        ∃ k∈(∅:Finset ℕ), cap k≤radialVisitCount (fun u => ‖pos T i (List.ofFn w) u-x‖) k t ∨
          failure k ((List.ofFn w).take t)) (n+1)).2.2 (Nat.lt_succ_of_le h)
    have observed : radialSpliceFailure T i n ((List.ofFn w).take (γ w)) := by
      rcases trigger with o | ⟨_,no,_⟩
      · exact o
      · exact (Finset.not_mem_empty _ no).elim
    have prefixWord : List.ofFn (read w)=(List.ofFn w).take n := prefixList fit w
    have seen : (List.ofFn (read w)).take (γ w)=(List.ofFn w).take (γ w) := by
      rw [prefixWord,List.take_take,min_eq_left h]
    have witnessed := greenSpliceFailure_cut T i n (γ w) (List.ofFn (read w)) List.length_ofFn h
      (seen.symm ▸ observed)
    obtain ⟨c,cn,discrepancy⟩ := witnessed
    exact mem_iUnion.mpr ⟨⟨c,Nat.lt_succ_of_le cn⟩,discrepancy⟩
  calc
    _ ≤ μ.real (⋃ c, E c) := measureReal_mono inclusion
    _ ≤ ∑ c, μ.real (E c) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ _c : Fin (n+1), 1/(n:ℝ)^200 := by
      apply Finset.sum_le_sum
      intro c _
      exact (measureReal_preimage_le_of_preserving preserve _).trans
        (splices i n c.val (Nat.lt_succ_iff.mp c.isLt) hn le_rfl)
    _ = _ := by simp [div_eq_mul_inv]


/-- Inputs supplied by the preceding stopped hitting and visit-cap
arguments. They are only needed at the active scales and at the final
comparison with the global stop. -/
def greenControllerEstimates {d : ℕ} {I L : Type*}
    [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]
    (T : Table (Cell d) I L) (i : I) (x : Cell d) (n M b L' : ℕ)
    (a : ℝ≥0∞) (ha : a≤1) (A B C : ℝ)
    (failure : ℕ → List (Rows I L) → Prop) : Prop :=
  let μ := words (tickLaw I L a ha) M
  let σ := fun j (w : Fin M → Rows I L) =>
    proposalSigma T i x n (greenActive b L' j) (greenCap A) failure w
  let R := fun (w : Fin M → Rows I L) t => ‖pos T i (List.ofFn w) t-x‖
  μ.real {w | ∃ t<σ 0 w, R w t≤4*(greenScale b 0:ℝ)} ≤
    B*(greenScale b 0:ℝ)^2/(1+‖x‖)^2 ∧
  ∀ j≤L',
    let k := greenScale b j
    let enter := {w | ∃ t<σ (j+1) w, R w t≤4*(k:ℝ)}
    μ.real enter≤B*(k:ℝ)^2/(1+‖x‖)^2 ∧
    μ.real {w | greenCap A k≤(capVisits (fun t => R w t≤(k:ℝ)) (σ (j+1) w)).card} ≤
      (k:ℝ)^(-100:ℝ)*μ.real {w | ∃ t<σ (j+1) w, R w t≤(k:ℝ)} ∧
    μ.real {w | ∃ t<σ (j+1) w, failure k ((List.ofFn w).take t)} ≤
      C*(k:ℝ)^(-100:ℝ)*μ.real enter

noncomputable def greenLargeConstant (A B C J : ℝ) (b : ℕ) : ℝ :=
  ((1+C)*B)*((greenCap A (greenScale b 0):ℝ)*(greenScale b 0:ℝ)^2+
    16*(A+1)+256)+4*(1+J)^2

noncomputable def greenSmallThreshold (b : ℕ) : ℝ := max 10000 ((2*(greenScale b 0:ℝ))^7)

noncomputable def greenUniformConstant (A B C J : ℝ) (b : ℕ) : ℝ :=
  max (greenLargeConstant A B C J b)
    ((greenSmallThreshold b+1)*(1+J*greenSmallThreshold b)^2)

set_option maxHeartbeats 1500000 in
/-- Green estimate at a horizon with active scales. Use the concrete
stopped hitting and cap inputs, and derive the global error directly from
the splice hypotheses. -/
theorem proposalGreenAtActiveHorizon {d : ℕ} {I L : Type*}
    [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]
    (T : Table (Cell d) I L) (i : I) (x : Cell d) (n M b L' : ℕ) (hn : 2≤n) (fit : n≤M)
    (top : b+L'=greenTopLevel n) (a : ℝ≥0∞) (ha : a≤1)
    (A B C J : ℝ) (A0 : 0≤A) (B0 : 0≤B) (C0 : 0≤C) (J0 : 0≤J) (reach : ‖x‖≤J*n)
    (failure : ℕ → List (Rows I L) → Prop)
    (splices : Splices T (tickLaw I L a ha) n)
    (inputs : greenControllerEstimates T i x n M b L' a ha A B C failure) :
    proposalGreenSum T i x n M a ha≤greenLargeConstant A B C J b/(1+‖x‖)^2 := by
  classical
  let μ := words (tickLaw I L a ha) M
  let hit := fun (w : Fin M → Rows I L) t => pos T i (List.ofFn w) t=x
  let σ := fun j (w : Fin M → Rows I L) =>
    proposalSigma T i x n (greenActive b L' j) (greenCap A) failure w
  let γ := fun w : Fin M → Rows I L => proposalSigma T i x n ∅ (greenCap A) failure w
  have eq : σ (L'+1)=γ := by funext w; simp [σ,γ,greenActive_closed]
  have ordered (j) (w) : σ j w≤σ (j+1) w := by
    dsimp only [σ,proposalSigma]
    rw [greenActive_erase]
    exact greenControllerStop_mono n (Finset.erase_subset _ _) _ _ _
  have caps (j) (hj : j≤L') (w) : greenCount hit (σ j) w≤greenCap A (greenScale b j) :=
    greenControllerCount T i x n _ (greenCap A) failure w _ (greenActive_current b L' j hj)
  have arrival := (show μ.real {w | ∃ t<σ 0 w, ‖pos T i (List.ofFn w) t-x‖≤4*(greenScale b 0:ℝ)} ≤
    B*(greenScale b 0:ℝ)^2/(1+‖x‖)^2 ∧ _ from inputs).1
  have small : μ.real {w | ∃ t<σ 0 w, hit w t}≤
      ((1+C)*B)*(greenScale b 0:ℝ)^2/(1+‖x‖)^2 := by
    have sub : {w | ∃ t<σ 0 w, hit w t} ⊆
        {w | ∃ t<σ 0 w, ‖pos T i (List.ofFn w) t-x‖≤4*(greenScale b 0:ℝ)} := by
      intro w hw
      obtain ⟨t,ht,e⟩ := hw
      change pos T i (List.ofFn w) t=x at e
      exact ⟨t,ht,by rw [e,sub_self,norm_zero]; positivity⟩
    refine ((measureReal_mono (μ := μ) sub).trans arrival).trans ?_
    gcongr
    nlinarith only [mul_nonneg C0 B0]
  have steps (j) (hj : j≤L') : μ.real {w | σ j w<σ (j+1) w}≤
      ((1+C)*B)/((greenScale b j:ℝ)^98)/(1+‖x‖)^2 := by
    have tests := inputs.2 j hj
    unfold σ
    rw [greenActive_erase]
    exact greenScaleStopComparison T i x n M _ a ha _ (greenCap A) failure C B C0
      (greenScale_pos ..)
      (by simpa only [greenActive_erase] using tests.1)
      (by simpa only [greenActive_erase] using tests.2.1)
      (by simpa only [greenActive_erase] using tests.2.2)
  have last : ∀ w, σ L' w≤γ w := by rw [← eq]; exact ordered L'
  have endGlobal (w) : γ w≤n+1 := (firstRecordTick_spec _ _).1
  have terminal := steps L' le_rfl
  rw [eq] at terminal
  exact greenTelescopeUniform μ hit σ γ n b L' (by omega) top
    A ((1+C)*B) J ‖x‖ A0 (by positivity) J0 (norm_nonneg _) reach
    (fun j _ => ordered j) caps last endGlobal small (fun j hj => steps j hj.le) terminal
    (greenGlobalStop_splice T i x n M hn fit a ha (greenCap A) failure splices)

set_option maxHeartbeats 1600000 in
/-- The manuscript's uniform proposal-clock Green bound for all finite
horizons. Quantitative comparison inputs are required only in the
reachable, active-scale case. -/
theorem proposalGreenUniform {d : ℕ} {I L : Type*}
    [Fintype I] [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]
    (T : Table (Cell d) I L) (i : I) (x : Cell d) (n M b : ℕ) (fit : n≤M)
    (a : ℝ≥0∞) (ha : a≤1) (A B C J : ℝ) (A0 : 0≤A) (B0 : 0≤B) (C0 : 0≤C) (J0 : 0≤J)
    (edge : ∀ i l u j, T i l=some (u,j) → ‖u‖≤J)
    (failure : ℕ → List (Rows I L) → Prop)
    (inputs : ‖x‖≤J*n → b≤greenTopLevel n → 100*(2^greenTopLevel n)^2<n →
      Splices T (tickLaw I L a ha) n ∧
      greenControllerEstimates T i x n M b (greenTopLevel n-b) a ha A B C failure) :
    proposalGreenSum T i x n M a ha≤greenUniformConstant A B C J b/(1+‖x‖)^2 := by
  classical
  let N := greenSmallThreshold b
  have N0 : 0≤N := (by norm_num : (0:ℝ)≤10000).trans (le_max_left ..)
  have d : 0<(1+‖x‖)^2 := by positivity
  have const : 0≤greenUniformConstant A B C J b :=
    (show 0≤(N+1)*(1+J*N)^2 by positivity).trans (le_max_right ..)
  by_cases far : J*n<‖x‖
  · rw [proposalGreenSum_unreachable T i x n M a ha J J0 edge far]
    exact div_nonneg const d.le
  · have reach := le_of_not_gt far
    by_cases big : b≤greenTopLevel n ∧ 100*(2^greenTopLevel n)^2<n
    · obtain ⟨splices,est⟩ := inputs reach big.1 big.2
      have hn : 2≤n := by
        have t : 0<(2:ℕ)^greenTopLevel n := by positivity
        have x : 0<((2:ℕ)^greenTopLevel n)^2 := pow_pos t _
        omega
      have upper := proposalGreenAtActiveHorizon T i x n M b (greenTopLevel n-b)
        hn fit (Nat.add_sub_of_le big.1) a ha A B C J A0 B0 C0 J0 reach failure splices est
      exact upper.trans (div_le_div_of_nonneg_right (le_max_left ..) d.le)
    · have small : (n:ℝ)≤N := greenSmallHorizon n b (by omega)
      have r := reach.trans (mul_le_mul_of_nonneg_left small J0)
      have rhs : 1+‖x‖≤1+J*N := by linarith only [r]
      have p := pow_le_pow_left₀ (by positivity : 0≤1+‖x‖) rhs 2
      refine (proposalGreenSum_trivial T i x n M a ha).trans ((le_div_iff₀ d).2 ?_)
      exact (mul_le_mul (add_le_add_right small 1) p (by positivity) (by positivity)).trans (le_max_right ..)

#print axioms greenCount_increment
#print axioms greenGlobalStop_splice
#print axioms proposalGreenAtActiveHorizon
#print axioms proposalGreenUniform


/-- A hit of the physical 4k ball satisfies the 8k test in the annulus
coordinates. This supplies the entrance-event conversion used at both
the smallest scale and the successive cap stops. -/
theorem greenEntranceFromWhitened {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {d : ℕ}
    (Y : Ω → ℕ → Cell d) (stop : Ω → ℕ) (W : Matrix (Fin d) (Fin d) ℝ) (x : Cell d)
    (k B : ℝ) (gain : ∀ z : Cell d, ‖Matrix.toEuclideanLin W z‖≤2*‖z‖)
    (bound : μ.real {w | ∃ t<stop w, ‖Matrix.toEuclideanLin W (Y w t-x)‖≤8*k} ≤
      B*(8*k)^2/(1+‖x‖)^2) :
    μ.real {w | ∃ t<stop w, ‖Y w t-x‖≤4*k} ≤ (64*B)*k^2/(1+‖x‖)^2 := by
  refine ((measureReal_mono (μ := μ) ?_).trans bound).trans_eq (by ring)
  intro w hw
  obtain ⟨t,ht,hit⟩ := hw
  refine ⟨t,ht,(gain _).trans ?_⟩
  change ‖Y w t-x‖≤4*k at hit
  linarith only [hit]

#print axioms greenEntranceFromWhitened

end ORRW.Theorem11.Coupling
