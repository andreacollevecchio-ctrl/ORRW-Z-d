import RecordedComparisonFailure

open MeasureTheory Set
open scoped Classical
namespace ORRW.Theorem11.Coupling
open PathMaximum ProposalArrays

/-- A dyadic scale within a constant factor of 32 r^1.05. -/
noncomputable def annulusLevel (r : ℝ) := 6 + Nat.log 2 ⌈r^(1.05:ℝ)⌉₊
noncomputable def annulusScale (r : ℝ) : ℕ := 2^annulusLevel r

theorem annulusScale_bounds (r : ℝ) (hr : 1≤r) :
    32*r^(1.05:ℝ) ≤ (annulusScale r:ℝ) ∧ (annulusScale r:ℝ) ≤ 128*r^(1.05:ℝ) := by
  let z := ⌈r^(1.05:ℝ)⌉₊
  have one := Real.one_le_rpow hr (by norm_num : (0:ℝ)≤1.05)
  have ceil : r^(1.05:ℝ) ≤ (z:ℝ) := Nat.le_ceil _
  have zp : z ≠ 0 := by intro hz; rw [hz] at ceil; norm_num at ceil; linarith
  have lo := Nat.pow_log_le_self 2 zp
  have hi := Nat.lt_pow_succ_log_self (by decide : 1<2) z
  have eq : annulusScale r = 64*2^(Nat.log 2 z) := by dsimp [annulusScale,annulusLevel,z]; rw [pow_add]; rfl
  have a : ((2^(Nat.log 2 z):ℕ):ℝ) ≤ z := by exact_mod_cast lo
  have b : (z:ℝ) < ((2^(Nat.log 2 z):ℕ):ℝ)*2 := by rw [pow_succ] at hi; exact_mod_cast hi
  have c : (z:ℝ) < r^(1.05:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  rw [eq,Nat.cast_mul,Nat.cast_ofNat]
  constructor <;> linarith

theorem annulusScale_time (r : ℝ) (hr : 1≤r) (n : ℕ) : annulusTicks n r ≤ (annulusScale r)^2 := by
  apply (min_le_right n _).trans
  apply Nat.ceil_le.mpr
  have rp := zero_le_one.trans hr
  have sz := (annulusScale_bounds r hr).1
  have eq : (r^(1.05:ℝ))^2 = r^(2.10:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul rp]; norm_num
  have e := Real.rpow_le_rpow_of_exponent_le hr (by norm_num : (2.01:ℝ) ≤ 2.10)
  have p := Real.rpow_nonneg rp (1.05:ℝ)
  push_cast
  exact (e.trans eq.ge).trans (pow_le_pow_left₀ p (by linarith) _)

/-- For radii above the largest available local scale, the global error n^.06
fits since .06/.15 times 1.05 is .42. Otherwise use the recorded scale. -/
theorem annulus_scale_choice (r : ℝ) (hr : 1≤r) (n : ℕ) (hn : 1≤n) (base j : ℕ)
    (lower : (greenScale base j:ℝ) ≤ 32*r^(1.05:ℝ)) :
    2*(n:ℝ)^(0.06:ℝ) ≤ 512*r^(0.42:ℝ) ∨
      (annulusScale r ∈ greenActive base (greenTopLevel n-base) j ∧
        2*(annulusScale r:ℝ)^(0.13:ℝ) ≤ 512*r^(0.42:ℝ)) := by
  have sz := annulusScale_bounds r hr
  have r0 := zero_le_one.trans hr
  by_cases within : annulusLevel r ≤ greenTopLevel n
  · right
    have lo : 2^(base+j) ≤ 2^annulusLevel r := by
      exact_mod_cast (lower.trans sz.1 : (greenScale base j:ℝ) ≤ (annulusScale r:ℝ))
    have idx : base+j ≤ annulusLevel r := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp lo
    refine ⟨(greenActive_mem _ _ _ _).mpr ⟨annulusLevel r-base,⟨by omega,by omega⟩,?_⟩,?_⟩
    · unfold greenScale annulusScale; congr 1; omega
    have e := Real.rpow_le_rpow (Nat.cast_nonneg _) sz.2 (by norm_num : (0:ℝ)≤0.13)
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg r0 _), ← Real.rpow_mul r0] at e
    have c : (128:ℝ)^(0.13:ℝ) ≤ 128 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤128) (by norm_num : (0.13:ℝ)≤1)
    have l := Real.rpow_le_rpow_of_exponent_le hr (by norm_num : (1.05:ℝ)*0.13 ≤ 0.42)
    have u := mul_le_mul c l (Real.rpow_nonneg r0 _) (by norm_num : (0:ℝ)≤128)
    linarith [Real.rpow_nonneg r0 (0.42:ℝ)]
  · left
    have h : 2^greenTopLevel n ≤ annulusScale r :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have top := (greenTopLevel_spec n hn).2
    have h' : ((2^greenTopLevel n:ℕ):ℝ) ≤ (annulusScale r:ℝ) := by exact_mod_cast h
    have le : (n:ℝ)^(0.15:ℝ) ≤ 256*r^(1.05:ℝ) := by linarith [sz.2]
    have e := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) _) le (by norm_num : (0:ℝ)≤0.4)
    rw [← Real.rpow_mul (Nat.cast_nonneg n),Real.mul_rpow (by norm_num) (Real.rpow_nonneg r0 _),
      ← Real.rpow_mul r0] at e
    norm_num at e
    have c : (256:ℝ)^(0.4:ℝ) ≤ 256 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤256) (by norm_num : (0.4:ℝ)≤1)
    have u := mul_le_mul_of_nonneg_right c (Real.rpow_nonneg r0 (0.42:ℝ))
    linarith only [e,u]

/-- Trimming the relative deadline at the first outer crossing preserves exactly
the inward crossing event, including strictness at the killing tick. -/
theorem inward_trim_outer (X : ℝ → ℝ) (deadline : ℕ) (T inner outer : ℝ) :
    inwardAtTicks X (firstRecordTick (fun j => outer ≤ X j) deadline) T inner outer ↔
      inwardAtTicks X deadline T inner outer := by
  let k := firstRecordTick (fun j : ℕ => outer ≤ X j) deadline
  have spec := firstRecordTick_spec (fun j : ℕ => outer ≤ X j) deadline
  constructor
  · rintro ⟨j,jT,jk,hx,hout⟩
    exact ⟨j,jT,jk.trans_le spec.1,hx,hout⟩
  · rintro ⟨j,jT,jk,hx,hout⟩
    refine ⟨j,jT,?_,hx,hout⟩
    apply lt_of_not_ge
    intro early
    exact (not_le_of_gt (hout k early)) (spec.2.2 (early.trans_lt jk))

#print axioms annulus_scale_choice
#print axioms inward_trim_outer
end ORRW.Theorem11.Coupling
