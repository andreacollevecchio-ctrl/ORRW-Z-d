import FineArrivalPath
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal InnerProductSpace BigOperators
namespace ORRW.Theorem11.Coupling
open ORRW.Theorem11.Occupation ORRW.Theorem11.PathMaximum
variable {d : ℕ}
variable {U : Finset (Cell d)} {Ξ : Type} [MeasurableSpace Ξ]

theorem fine_continue_at_time (B : OccupationBrownian d Ξ) (hd : 4 ≤ d)
    {F : Finset U} {m l a n k : ℕ} (cover : FineCoverAt F m l) (big : d ≤ l)
    {D J : ℝ} (hD : 1 ≤ D) (hJ : 20*(d:ℝ) ≤ J) (ha : fineLateCut d m (2*D) < a)
    (lo : (a*l)^2 ≤ n) (up : n ≤ 4*(a*l)^2) (z y : Cell d) :
    3/4 * B.law.real (gridFrom B y 0 k ⁻¹' fineArrival F z l a k (fineFar d m D) J) ≤
      B.law.real {b | fineEscapeEvent B F l z D ((3*J+4)*a) (k+n) y b} := by
  haveI := B.probability
  let Z := gridFrom B y 0 k
  let W := fun b (i : Fin (n+1)) => B.path ((k+i.val:ℕ):ℝ) b - B.path (k:ℝ) b
  have mz : Measurable Z := measurable_pi_lambda _ fun _ => measurable_const.add (B.measurablePath _)
  have mw : Measurable W := measurable_pi_lambda _ fun _ =>
    (B.measurablePath _).sub (B.measurablePath _)
  have ind : IndepFun Z W B.law := by
    have add : Measurable (fun x : Fin (k+1) → Cell d => fun i => y + x i) :=
      measurable_pi_lambda _ fun _ => measurable_const.add (measurable_pi_apply _)
    unfold Z gridFrom
    simpa only [W,Nat.zero_add,Function.comp_def,id_eq] using
      (indep_past_block B k n).comp add measurable_id
  have tail (x : Fin (k+1) → Cell d) (hx : x ∈ fineArrival F z l a k (fineFar d m D) J) :
      3/4 ≤ B.law.real {b | fineLastGood F l a n D J (x (Fin.last k)) (W b)} := by
    have eq : W = fun b (j : Fin (n+1)) => (shiftBM B k).path (j.val:ℝ) b := by
      funext b j
      exact (shiftBM_path B k j.val b).symm
    rw [eq]
    exact fine_last_probability (shiftBM B k) hd cover big hD hJ ha lo up _ hx.2
  have keep := markov_step B.law Z W mz mw ind _ _ (measurable_fineArrival ..)
    (measurable_fineLastGood F l a k n D J) (3/4) (by norm_num) tail
  exact keep.trans (measureReal_mono (fun b hb => fineArrival_path B
    ((by positivity : 0 ≤ 20*(d:ℝ)).trans hJ) hb.1 hb.2))

theorem fine_continue_to_four (B : OccupationBrownian d Ξ) (hd : 4 ≤ d)
    {F : Finset U} {m l a n : ℕ} (cover : FineCoverAt F m l) (big : d ≤ l)
    {D J : ℝ} (hD : 1 ≤ D) (hJ : 20*(d:ℝ) ≤ J) (ha : fineLateCut d m (2*D) < a)
    (time : n ≤ (a*l)^2 + l^2) (z y : Cell d) :
    3/4 * B.law.real (gridFrom B y 0 (l^2+n) ⁻¹'
      fineArrival F z l a (l^2+n) (fineFar d m D) J) ≤
      B.law.real {b | fineEscapeEvent B F l z D ((3*J+4)*a) (4*a^2*l^2) y b} := by
  have small : l^2 ≤ (a*l)^2 :=
    Nat.pow_le_pow_left (Nat.le_mul_of_pos_left l (by omega)) 2
  have room : l^2+n ≤ 3*(a*l)^2 := by omega
  obtain ⟨u,eq⟩ := Nat.exists_eq_add_of_le (show l^2+n ≤ 4*(a*l)^2 by omega)
  rw [mul_assoc 4,← mul_pow,eq]
  exact fine_continue_at_time B hd cover big hD hJ ha (by omega) (by omega) z y
end ORRW.Theorem11.Coupling
