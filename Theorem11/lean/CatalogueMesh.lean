import CataloguePacking

open Set Filter
open scoped Classical
namespace ORRW.Theorem11.Coupling.OuterEntrance
open ProposalArrays PathMaximum ORRW.ControllerTriggers
variable {d : ℕ}

/-- Choose Q after k₀ and ξ after k₁. The numeric slack allows a grid in each surviving band. -/
structure Mesh (d : ℕ) where
  k₀ : ℕ
  Q : ℕ
  δ : ℝ
  k₁ : ℕ
  ξ : ℝ
  q : 2 ≤ Q
  dq : 1 ≤ δ*Q
  small : 1000*δ*(k₀+1) ≤ 1
  pos : 0 < ξ
  narrow : 100*ξ*(((1+16*Q:ℕ)^d*k₁:ℕ)+1 : ℝ) ≤ δ

namespace Mesh
variable (g : Mesh d)
def balls := (1+16*g.Q)^d
def exceptions := g.balls*g.k₁
def holes := g.k₁*21^d + 81^d + (1+80*g.Q)^d
abbrev Tag := Fin (g.k₀+1) × Fin (g.exceptions+1)
noncomputable def base (i : Fin (g.k₀+1)) : ℝ := 1.2 + 20*g.δ*i.val
noncomputable def theta (a : g.Tag) : ℝ := g.base a.1 + 14*g.ξ*a.2.val

theorem delta_pos : 0 < g.δ := by
  by_contra! h
  linarith [g.dq,mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg g.Q : (0:ℝ) ≤ g.Q)]

theorem delta_le : g.δ ≤ 0.001 := by
  nlinarith [g.small,mul_nonneg g.delta_pos.le (Nat.cast_nonneg g.k₀ : (0:ℝ) ≤ g.k₀)]

theorem xi_le : 100*g.ξ ≤ g.δ := by
  have bound : 100*g.ξ*((g.exceptions:ℝ)+1) ≤ g.δ := g.narrow
  nlinarith [mul_nonneg g.pos.le (Nat.cast_nonneg g.exceptions : (0:ℝ) ≤ g.exceptions)]

theorem shift (a : g.Tag) : g.base a.1 ≤ g.theta a ∧ g.theta a ≤ g.base a.1+g.δ := by
  have h : (a.2.val:ℝ) ≤ g.exceptions := by exact_mod_cast Nat.le_of_lt_succ a.2.isLt
  have b : 100*g.ξ*((g.exceptions:ℝ)+1) ≤ g.δ := g.narrow
  unfold theta
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (by linarith [g.pos]) (Nat.cast_nonneg _))
  · nlinarith [g.pos,mul_le_mul_of_nonneg_left h g.pos.le,
      mul_nonneg g.pos.le (Nat.cast_nonneg a.2.val : (0:ℝ) ≤ a.2.val)]

theorem range (a : g.Tag) : 1.18 ≤ g.theta a ∧ g.theta a ≤ 1.35 := by
  have h : (a.1.val:ℝ) ≤ g.k₀ := by exact_mod_cast Nat.le_of_lt_succ a.1.isLt
  obtain ⟨lo,hi⟩ := g.shift a
  unfold base at lo hi
  constructor
  · linarith [mul_nonneg g.delta_pos.le (Nat.cast_nonneg a.1.val : (0:ℝ) ≤ a.1.val)]
  · linarith [g.small,g.delta_pos,mul_le_mul_of_nonneg_left h g.delta_pos.le]

theorem coarse_grid (c : Cell d) (R : ℝ) (rp : 0 < R) (S : Finset (Cell d))
    (size : S.card ≤ g.k₀) :
    ∃ i : Fin (g.k₀+1), ∀ y ∈ S, 8*g.δ*R < |dist y c - g.base i*R| := by
  obtain ⟨i,hi⟩ := avoid_radii S (fun y => dist y c) g.k₀ size (1.2*R)
    (20*g.δ*R) (8*g.δ*R) (by linarith [mul_pos g.delta_pos rp]) (by have := g.delta_pos; positivity)
  refine ⟨i,fun y hy => ?_⟩
  rw [show g.base i*R = 1.2*R+20*g.δ*R*i.val by unfold base; ring]
  exact hi y hy

theorem fine_grid (c : Cell d) (R : ℝ) (rp : 0 < R) (i : Fin (g.k₀+1))
    (S : Finset (Cell d)) (size : S.card ≤ g.exceptions) :
    ∃ j : Fin (g.exceptions+1), ∀ y ∈ S, 6*g.ξ*R < |dist y c - g.theta (i,j)*R| := by
  obtain ⟨j,hj⟩ := avoid_radii S (fun y => dist y c) g.exceptions size (g.base i*R)
    (14*g.ξ*R) (6*g.ξ*R) (by linarith [mul_pos g.pos rp]) (by have := g.pos; positivity)
  refine ⟨j,fun y hy => ?_⟩
  rw [show g.theta (i,j)*R = g.base i*R+14*g.ξ*R*j.val by unfold theta; dsimp; ring]
  exact hj y hy

/-- A fixed grid always exists. The coarse parameters are independent of k₁. -/
theorem exists_grid (d k₀ : ℕ) :
    ∃ (Q : ℕ) (δ : ℝ), ∀ k₁ : ℕ, ∃ g : Mesh d,
      g.k₀ = k₀ ∧ g.Q = Q ∧ g.δ = δ ∧ g.k₁ = k₁ := by
  let Q := 1000*(k₀+1)
  let δ := 1/(Q:ℝ)
  have q : 2 ≤ Q := by unfold Q; omega
  have qp : (0:ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have dp : 0 < δ := by unfold δ; positivity
  refine ⟨Q,δ,fun k₁ => ?_⟩
  let n := (1+16*Q)^d*k₁
  let ξ := δ/(100*((n:ℝ)+1))
  refine ⟨⟨k₀,Q,δ,k₁,ξ,q,?_,?_,by unfold ξ; positivity,?_⟩,rfl,rfl,rfl,rfl⟩
  · unfold δ; rw [div_mul_cancel₀ _ qp.ne']
  · have eq : (Q:ℝ) = 1000*((k₀:ℝ)+1) := by unfold Q; push_cast; rfl
    rw [show 1000*δ*((k₀:ℝ)+1) = δ*Q by rw [eq]; ring]
    unfold δ; rw [div_mul_cancel₀ _ qp.ne']
  · change 100*ξ*((n:ℝ)+1) ≤ δ
    unfold ξ
    have h : (0:ℝ) < 100*((n:ℝ)+1) := by positivity
    rw [mul_comm 100, mul_assoc, div_mul_cancel₀ _ h.ne']

end Mesh
end ORRW.Theorem11.Coupling.OuterEntrance
