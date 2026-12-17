import CatalogueFlags
import OuterRingScales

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

structure Scales (R : ℕ) (J : ℝ) : Prop where
  large : f.g.Q ≤ R
  sp : 2 ≤ R/f.g.Q
  rp : 0 < (rScale d R:ℝ)
  coarse : ((R/f.g.Q:ℕ):ℝ) ≤ f.g.δ*R
  movement : (hScale (R/f.g.Q:ℕ):ℝ)*J ≤ (R/f.g.Q:ℕ)
  fast : (hScale (rScale d (R/f.g.Q:ℕ)):ℝ)*J ≤ (R/f.g.Q:ℕ)
  radius : (rScale d (R/f.g.Q:ℕ):ℝ)^d ≤ f.g.ξ*R

theorem scales (hd : 1 ≤ d) (J : ℝ) (hJ : 0 ≤ J) :
    ∀ᶠ R : ℕ in atTop, f.Scales R J := by
  have e : eta d * d ≤ 1/1000 := by
    have h : (1:ℝ) ≤ d := by exact_mod_cast hd
    have eq := eta_mul_sq hd
    nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg (eta_pos hd).le (Nat.cast_nonneg d))]
  have grow := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.999)).comp tendsto_natCast_atTop_atTop
  have grow' := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.96)).comp tendsto_natCast_atTop_atTop
  have qp : 0 < f.g.Q := by have := f.g.q; omega
  have div : Tendsto (fun R : ℕ => R/f.g.Q) atTop atTop := by
    refine tendsto_atTop.2 (fun n => ?_)
    filter_upwards [eventually_ge_atTop (n*f.g.Q)] with R h using (Nat.le_div_iff_mul_le qp).2 h
  obtain ⟨M,_,smaller⟩ := rScale_between hd 1
  filter_upwards [eventually_ge_atTop f.g.Q, div.eventually_ge_atTop 2,
    div.eventually_ge_atTop M, (grow'.comp div).eventually_ge_atTop (2*J),
    grow.eventually_ge_atTop ((2:ℝ)^d/f.g.ξ)] with R hR hs hm mv rad
  let s := R/f.g.Q
  have sr : s ≤ R := Nat.div_le_self .. 
  have s1 : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by exact Nat.le_trans (by decide : 1 ≤ 2) hs)
  have s0 := zero_lt_one.trans_le s1
  have R1 : (1:ℝ) ≤ R := s1.trans (by exact_mod_cast sr)
  have R0 := zero_lt_one.trans_le R1
  change 2*J ≤ (s:ℝ)^(0.96:ℝ) at mv
  have move : (hScale s:ℝ)*J ≤ (s:ℝ) := by
    apply (mul_le_mul_of_nonneg_right (ceil_rpow_le s1 (by norm_num : (0:ℝ) ≤ 0.04)) hJ).trans
    have h := mul_le_mul_of_nonneg_right mv (Real.rpow_nonneg s0.le (0.04:ℝ))
    rw [← Real.rpow_add s0] at h
    norm_num at h
    linarith only [h]
  refine ⟨hR,hs,zero_lt_one.trans_le (one_le_rScale hd R1),?_,move,?_,?_⟩
  · have le : (f.g.Q:ℝ)*s ≤ R := by exact_mod_cast (Nat.mul_div_le R f.g.Q)
    exact le_trans (by simpa only [one_mul,mul_assoc] using
      mul_le_mul_of_nonneg_right f.g.dq s0.le) (mul_le_mul_of_nonneg_left le f.g.delta_pos.le)
  · have le : (rScale d s:ℝ) ≤ s := by exact_mod_cast (smaller s hm).2.le
    exact le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (hScale_mono (Nat.cast_nonneg _) le)) hJ) move
  · have le := (Nat.cast_le (α:=ℝ)).mpr (rScale_mono d (Nat.cast_nonneg s) (by exact_mod_cast sr : (s:ℝ) ≤ R))
    have r : (2:ℝ)^d ≤ f.g.ξ*(R:ℝ)^(0.999:ℝ) := by
      rw [mul_comm]
      exact (div_le_iff₀ f.g.pos).mp rad
    calc
      _ ≤ (2*(R:ℝ)^eta d)^d := pow_le_pow_left₀ (Nat.cast_nonneg _) (le.trans (rScale_le hd R1)) _
      _ = (2:ℝ)^d*(R:ℝ)^(eta d*d) := by rw [mul_pow,Real.rpow_mul_natCast R0.le]
      _ ≤ (f.g.ξ*(R:ℝ)^(0.999:ℝ))*(R:ℝ)^(0.001:ℝ) :=
        mul_le_mul r (Real.rpow_le_rpow_of_exponent_le R1 (by linarith)) (by positivity)
          (mul_nonneg f.g.pos.le (by positivity))
      _ = _ := by rw [mul_assoc,← Real.rpow_add R0]; norm_num

theorem net_size (R : ℕ) (hr : f.g.Q ≤ R) (sp : 0 < ((R/f.g.Q:ℕ):ℝ))
    (c : Cell d) (A : Finset (Cell d)) (inside : ∀ x ∈ A, dist x c ≤ 2*R)
    (sep : separated id (((R/f.g.Q:ℕ):ℝ)/2) A) : A.card ≤ f.g.balls := by
  let s : ℝ := (R/f.g.Q:ℕ)
  have pos : 0 < s := sp
  have est := packing_count A c (2*R) (s/2) (by positivity) (by positivity)
    (fun _ hx _ hy ne => sep hx hy ne) inside
  have q : (R:ℝ) ≤ 2*f.g.Q*s := f.coarse_scale R hr
  have h : 1+2*(2*(R:ℝ))/(s/2) ≤ 1+16*(f.g.Q:ℝ) := by
    apply add_le_add le_rfl
    apply (div_le_iff₀ (by positivity : 0 < s/2)).2
    linarith
  unfold Mesh.balls
  exact_mod_cast est.trans (pow_le_pow_left₀ (by positivity) h d)

end Family
end ORRW.Theorem11.Coupling.OuterEntrance

