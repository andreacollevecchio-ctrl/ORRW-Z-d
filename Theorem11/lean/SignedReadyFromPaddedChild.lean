import SignedPrefixFromPadded

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace ORRW.Theorem11.Coupling
open ProposalArrays PathMaximum TypeSynchronization
variable {d : ℕ} {L : Type*} [Fintype L] [Nonempty L] [MeasurableSpace L] [MeasurableSingletonClass L]

private theorem doubled_tile_fit : ∀ᶠ n : ℕ in atTop, 25*freshh (freshB (2*n)) ≤ freshH n := by
  have large := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.015)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 100
  filter_upwards [large,eventually_ge_atTop 1] with n hn hn1
  change 100 ≤ (n:ℝ)^(0.015:ℝ) at hn
  have one : (1:ℝ)≤n := by exact_mod_cast hn1
  have pos : (0:ℝ)<n := by linarith
  let m := 2*n
  have root := (freshB_le_sqrt m).trans (show Real.sqrt (m:ℝ)/20≤Real.sqrt m by nlinarith [Real.sqrt_nonneg (m:ℝ)])
  have powbd := Real.rpow_le_rpow (Nat.cast_nonneg (freshB m)) root (by norm_num : (0:ℝ)≤0.04)
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul (Nat.cast_nonneg m)] at powbd
  norm_num at powbd
  have tile := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg (freshB m)) (0.04:ℝ))
  change (freshh (freshB m):ℝ) < _ at tile
  have doub : (m:ℝ)^(0.02:ℝ) ≤ 2*(n:ℝ)^(0.02:ℝ) := by
    dsimp [m]
    rw [Nat.cast_mul,Real.mul_rpow (by positivity) pos.le]
    norm_cast
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg pos.le _)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : 1≤(2:ℝ)) (by norm_num : (0.02:ℝ)≤1)).trans_eq (Real.rpow_one _)
  have unit := Real.one_le_rpow one (by norm_num : (0:ℝ)≤0.02)
  have split : (n:ℝ)^(0.035:ℝ)=(n:ℝ)^(0.02:ℝ)*(n:ℝ)^(0.015:ℝ) := by rw [←Real.rpow_add pos]; norm_num
  have width : (n:ℝ)^(0.035:ℝ) ≤ (freshH n:ℝ) := Nat.le_ceil _
  rw [split] at width
  have growth := mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg pos.le (0.02:ℝ))
  exact_mod_cast (show (25:ℝ)*freshh (freshB m)≤freshH n by linarith)

private theorem doubled_budget : ∀ᶠ n : ℕ in atTop,
    2*(((2*n:ℕ):ℝ)^(-1000:ℝ)+(((2*n:ℕ):ℝ)+1)^2*(2*Real.exp (-(freshH n:ℝ)/20000))) ≤ 1/(n:ℝ)^2 := by
  have lim := (bernsteinTail 4 0.035 (1/20000) (by norm_num) (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/100)),eventually_ge_atTop 2] with n small hn
  change (n:ℝ)^(4:ℝ)*Real.exp (-(1/20000)*(n:ℝ)^(0.035:ℝ)) < 1/100 at small
  rw [show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast] at small
  have two : (2:ℝ)≤n := by exact_mod_cast hn
  have pos : (0:ℝ)<n := by linarith
  have wide : (n:ℝ)^(0.035:ℝ) ≤ (freshH n:ℝ) := Nat.le_ceil _
  have expbd : Real.exp (-(freshH n:ℝ)/20000) ≤ Real.exp (-(1/20000)*(n:ℝ)^(0.035:ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have ctrl := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤2*n by linarith) (by norm_num : (-1000:ℝ)≤ -2)
  rw [Real.rpow_neg (x := 2*(n:ℝ)) (by positivity) (2:ℝ),Real.rpow_two] at ctrl
  push_cast
  apply (le_div_iff₀ (sq_pos_of_pos pos)).mpr
  have cost : (2*(n:ℝ)+1)^2 ≤ 9*(n:ℝ)^2 := by nlinarith [sq_nonneg ((n:ℝ)-1)]
  have scaled := mul_le_mul_of_nonneg_right expbd (show 0≤(n:ℝ)^4 by positivity)
  have ctrl' : (2*(n:ℝ))^(-1000:ℝ)*(n:ℝ)^2 ≤ 1/4 := by
    apply (mul_le_mul_of_nonneg_right ctrl (sq_nonneg _)).trans_eq
    field_simp
    ring
  have loss := mul_le_mul_of_nonneg_right cost (show 0≤Real.exp (-(freshH n:ℝ)/20000)*(n:ℝ)^2 by positivity)
  nlinarith only [small,scaled,ctrl',loss]

/-- Transfer a simultaneous estimate on the half-idle table to the fixed
signed word, including the change of the logarithm from log(2n) to log n. -/
theorem signed_ready_windows_of_long_windows {T : Table (Cell d) Unit L} (K : ℝ) (hK : 0≤K) :
    ∀ᶠ n : ℕ in atTop, ∀ (a : ℝ≥0∞) (ha : a≤1),
      (iid (tickLaw Unit (L×Bool) a ha) (2*n)).real
        {w | ¬∀ b h, 25*freshh (freshB (2*n))≤h → b+h≤2*n →
          (18:ℝ)/25*h ≤ rc (ReadyAt (pos (halfIdleTable T) () (List.ofFn w)) K (2*n)) b h} ≤
        ((2*n:ℕ):ℝ)^(-1000:ℝ) →
      (iid (tickLaw Unit L a ha) n).real {w | ¬∀ b, b+freshH n≤n →
        (7:ℝ)/10*freshH n ≤ rc (ReadyAt (pos T () (List.ofFn w)) (2*K+1) n) b (freshH n)} ≤ 1/(n:ℝ)^2 := by
  filter_upwards [doubled_tile_fit,doubled_budget,eventually_ge_atTop 2] with n tile budget hn
  intro a ha ctrl
  have get := active_windows_of_padded_ready (2*n) a ha K ctrl
  let H := freshH n
  let A := {q : List (Rows Unit L) | ¬∀ b, b+H≤n → (7:ℝ)/10*H ≤ rc (ReadyAt (pos T () q) (2*K+1) n) b H}
  let B := {p : List (Rows Unit (L×Bool)) | let q := activeProposals p
            ∃ u v, H≤v ∧ u+v≤q.length ∧ (rc (ReadyAt (pos T () q) K (2*n)) u v : ℝ)<7/10*v}
  apply (signed_prefix_event_le_padded a ha n A B ?_).trans
  · exact (mul_le_mul_of_nonneg_left (get H tile) (by norm_num)).trans budget
  · intro p _ enough fail
    change ¬∀ b, _ → _ at fail
    push_neg at fail
    obtain ⟨b,fit,bad⟩ := fail
    let q := activeProposals p
    refine ⟨b,H,le_rfl,fit.trans enough,lt_of_le_of_lt ?_ bad⟩
    apply Nat.cast_le.mpr
    apply rc_mono_pred
    intro t _ ht ready
    have now (j : ℕ) (hj : j≤n) : pos T () (q.take n) j = pos T () q j := by simp [pos,List.take_take,Nat.min_eq_left hj]
    have tr : traceSet (pos T () (q.take n)) t=traceSet (pos T () q) t := by
      ext x
      simp only [traceSet,Finset.mem_image,Finset.mem_range]
      constructor <;> rintro ⟨j,hj,eq⟩ <;> refine ⟨j,hj,?_⟩
      · rwa [now j (by omega)] at eq
      · rwa [now j (by omega)]
    change ReadyAt (pos T () (q.take n)) (2*K+1) n t
    unfold ReadyAt at ready ⊢
    rw [tr,now t (by omega)]
    have two : (2:ℝ)≤n := by exact_mod_cast hn
    have pos : (0:ℝ)<n := by linarith
    have lg := Real.log_le_log (by norm_num : 0<(2:ℝ)) two
    push_cast at ready
    rw [Real.log_mul (by norm_num) pos.ne'] at ready
    exact ready.trans (by nlinarith [mul_le_mul_of_nonneg_left lg hK])

/-- The fixed n signed-proposal word satisfies the ready-window estimate
needed by the variance proof using a child estimate at padded horizon 2n.
The potential uses the signed horizon n with adjusted constant 2K+1. -/
theorem signed_ready_windows_of_padded_child {T : Table (Cell d) Unit L}
    (e : Cell d ≃L[ℝ] Cell d) (lat : TableInLattice (halfIdleTable T) e) (hd : 1 ≤ d)
    (J : ℝ) (hJ : 0 ≤ J) (step : ∀ r z, ‖(tick (halfIdleTable T) r z).1-z.1‖ ≤ J)
    (K Cv : ℝ) (hK : 0 ≤ K) (hCv : 0 < Cv) :
    ∀ᶠ n : ℕ in atTop, ∀ (a : ℝ≥0∞) (ha : a≤1),
      SpliceChildAt (halfIdleTable T) (tickLaw Unit (L×Bool) a ha) (2*n) K Cv →
      (iid (tickLaw Unit L a ha) n).real {w | ¬∀ b, b+freshH n≤n →
        (7:ℝ)/10*freshH n ≤ rc (ReadyAt (pos T () (List.ofFn w)) (2*K+1) n) b (freshH n)} ≤ 1/(n:ℝ)^2 := by
  have ctrl := long_ready_windows_of_child_estimates e lat hd J hJ step K Cv hK hCv
  have ev := (tendsto_atTop_mono (fun n : ℕ => show n≤2*n by omega) tendsto_id).eventually ctrl
  filter_upwards [ev,signed_ready_windows_of_long_windows (T := T) K hK] with n get transfer
  intro a ha child
  exact transfer a ha (get _ child ())

#print axioms signed_ready_windows_of_long_windows
#print axioms signed_ready_windows_of_padded_child
end ORRW.Theorem11.Coupling
