import IndependentJumpRows

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped Classical ENNReal
namespace ORRW.FreshLatticeSymmetry.NN
open ORRW.Theorem11.ProposalArrays ORRW.Theorem11.JumpClock ORRW.Theorem11.GridCoupling
open ORRW.Theorem11.GridCoupling.GenuineJump ORRW.Theorem11.Coupling
variable {d : ℕ}
local notation "T" => latticeTable d
local notation "s₀" => start0 d
abbrev LatticeMarks (d : ℕ) := Finset (Sym2 (Zd d))

/-- Encode absolute undirected lattice edges in the relative marked state used by the ticks. -/
def latticeState (x : Zd d) (H : LatticeMarks d) : State (Zd d) Unit :=
  (x,(),H.image (Sym2.map (fun z => (z-x,()))))

private theorem local_edge (x : Zd d) (u : Dir d) (H : LatticeMarks d) :
    s(((0 : Zd d),()),(stepVec u,())) ∈ (latticeState x H).2.2 ↔ edgeFrom x u ∈ H := by
  let f := fun z : Zd d => (z-x,())
  have inj : Function.Injective f := by intro y z eq; exact sub_left_inj.mp (congrArg Prod.fst eq)
  have same : Sym2.map f (edgeFrom x u) = s(((0 : Zd d),()),(stepVec u,())) := by simp [edgeFrom,f]
  change _ ∈ H.image (Sym2.map f) ↔ _
  rw [← same,Finset.mem_image]
  exact ⟨fun ⟨v,hv,eq⟩ => Sym2.map.injective inj eq ▸ hv,fun h => ⟨_,h,rfl⟩⟩

private def oldAt (x : Zd d) (H : LatticeMarks d) (u : Dir d) := decide (edgeFrom x u ∈ H)

private theorem tick_accepted (x : Zd d) (H : LatticeMarks d) (p : Dir d × Bool)
    (pass : p ∈ acceptable (oldAt x H)) :
    tick T (fun _ => p) (latticeState x H) =
      latticeState (x+stepVec p.1) (insert (edgeFrom x p.1) H) := by
  have good : s(((0 : Zd d),()),(stepVec p.1,())) ∈ (latticeState x H).2.2 ∨ p.2=true := by
    simpa [acceptable,oldAt,local_edge] using pass
  change _ ∈ H.image _ ∨ _ at good
  simp only [tick,localTick,latticeTable,latticeState,good,if_true,Finset.image_insert,Finset.image_image]
  have combine : (Sym2.map (fun v : Zd d × Unit => (v.1-stepVec p.1,v.2))) ∘
      Sym2.map (fun z : Zd d => (z-x,())) = Sym2.map (fun z => (z-(x+stepVec p.1),())) := by
    funext e; rw [Function.comp_apply,Sym2.map_map]
    congr 1
    funext z; simp [Function.comp_def,sub_add_eq_sub_sub]
  rw [combine]
  simp only [edgeFrom,Sym2.map_pair_eq,zero_sub,sub_self,add_sub_cancel_left,sub_add_eq_sub_sub]
  apply congrArg (fun H' : Marks (Zd d) Unit => (x+stepVec p.1,(),H'))
  ext e
  simp only [Finset.mem_insert,Finset.mem_image]

private theorem tick_rejected (x : Zd d) (H : LatticeMarks d) (p : Dir d × Bool)
    (no : p ∉ acceptable (oldAt x H)) : tick T (fun _ => p) (latticeState x H) = latticeState x H := by
  have neg : ¬(s(((0 : Zd d),()),(stepVec p.1,())) ∈ (latticeState x H).2.2 ∨ p.2=true) := by
    simpa [acceptable,oldAt,local_edge] using no
  change ¬(_ ∈ H.image _ ∨ _) at neg
  simp only [tick,localTick,latticeTable,latticeState,if_neg neg,add_zero]

private theorem run_snoc (s : State (Zd d) Unit) (p : JumpWord d) (r : TickRow d) :
    run T s (p++[r]) = tick T r (run T s p) := by simp [run,List.foldl_append]

/-- A direction atom specifies the entire next marked state, however many
rejections precede the accepted pair. -/
theorem jump_on_direction (x : Zd d) (H : LatticeMarks d) (v : JumpRow d) (u : Dir d)
    (h : v ∈ directionEvent (oldAt x H) u) :
    run T (latticeState x H) (firstWord (latticeState x H) (packRow v)) =
      latticeState (x+stepVec u) (insert (edgeFrom x u) H) := by
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp h
  let s := latticeState x H
  let ω := packRow v
  have no (t) (ht : t<k) : v t ∉ acceptable (oldAt x H) := by
    simpa [ht.ne] using hk t (Finset.mem_range.mpr (by omega))
  have yes := hk k (Finset.mem_range.mpr (by omega))
  simp only [if_pos rfl] at yes
  have label : (v k).1=u := yes.1
  have pass : v k ∈ acceptable (oldAt x H) := by
    obtain ⟨_,coin⟩ := yes
    cases b : oldAt x H u <;> simp_all [acceptable]
  have pre (t : ℕ) : t ≤ k → run T s (prefixRows ω t)=s ∧ jcAt T s ω t=0 := by
    induction t with
    | zero => simp [prefixRows,run,jcAt,jumpCount]
    | succ t ih =>
      intro ht
      obtain ⟨st,cnt⟩ := ih (by omega)
      have stay := tick_rejected x H (v t) (no t (by omega))
      have eq : prefixRows ω (t+1) = prefixRows ω t ++ [ω t] := by simp [prefixRows,List.range_succ]
      constructor
      · rw [eq,run_snoc,st]; exact stay
      · change jumpCount T s (prefixRows ω (t+1))=0
        rw [eq,jumpCount_append,st, show jumpCount T s (prefixRows ω t)=0 from cnt]
        simp [jumpCount,show tick T (ω t) s=s from stay,jump]
  have after : tick T (ω k) s = latticeState (x+stepVec u) (insert (edgeFrom x u) H) := by
    simpa only [label] using tick_accepted x H (v k) pass
  have moved : jump (vertex s) (vertex (tick T (ω k) s))=1 := by
    rw [after]; apply if_neg; intro eq
    have z : x = x + stepVec u := congrArg Prod.fst eq
    exact stepVec_ne_zero u (by simpa using z.symm)
  have eqw : prefixRows ω (k+1) = prefixRows ω k ++ [ω k] := by simp [prefixRows,List.range_succ]
  have atK := pre k le_rfl
  have hit : 1 ≤ jcAt T s ω (k+1) := by
    simp only [jcAt,eqw,jumpCount_append,atK.1,jumpCount,moved,add_zero]
    omega
  have tm : genTime T s ω 1=k+1 := by
    apply le_antisymm (Nat.sInf_le (s := {t | 1 ≤ jcAt T s ω t}) hit)
    apply Nat.le_of_not_gt
    intro before
    change genTime T s ω 1 < k+1 at before
    have first := (genTime_spec (show ∃ t, 1 ≤ jcAt T s ω t from ⟨_,hit⟩)).1
    rw [(pre _ (by omega)).2] at first
    omega
  change run T s (prefixRows ω (genTime T s ω 1)) = _
  rw [tm,eqw,run_snoc,atK.1,after]

noncomputable def rowDrive (s : State (Zd d) Unit) :
    (n : ℕ) → (Fin n → JumpRow d) → State (Zd d) Unit
  | 0, _ => s
  | n+1, v =>
    let z := rowDrive s n (fun j => v j.castSucc)
    run T z (firstWord z (packRow (v (Fin.last n))))

theorem run_rowHistory (n : ℕ) (v : Fin n → JumpRow d) :
    run T s₀ (jumpRowHistory n v) = rowDrive s₀ n v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [jumpRowHistory,appendJump,rowDrive]
    simp only [run,List.foldl_append] at ih ⊢
    rw [ih]

private theorem trail_snoc (x : Zd d) (ls : List (Dir d)) (u : Dir d) :
    trail x (ls++[u]) = ((trail x ls).1 + stepVec u, insert (edgeFrom (trail x ls).1 u) (trail x ls).2) := by
  induction ls generalizing x with
  | nil => simp [trail,edgeFrom]
  | cons l ls ih => simp [trail,ih,Finset.insert_comm]

private theorem atom_init {n : ℕ} {z : Fin (n+1) → Dir d} {v : Fin (n+1) → JumpRow d}
    {H : LatticeMarks d} (ok : v ∈ pathAtom (latticeOld H) z) :
    (fun j : Fin n => v j.castSucc) ∈ pathAtom (latticeOld H) (fun j => z j.castSucc) := by
  intro j _
  have he : (List.ofFn (fun j : Fin n => z j.castSucc)).take j.val = (List.ofFn z).take j.val := by
    apply List.ext_getElem
    · simp only [List.length_take,List.length_ofFn,Nat.min_eq_left j.isLt.le,
        Nat.min_eq_left (show j.val≤n+1 by omega)]
    · intro k hk hk'; simp only [List.getElem_take,List.getElem_ofFn]; rfl
  simpa only [he] using ok j.castSucc (Set.mem_univ _)

/-- On every marked path atom, the direct row construction follows its prescribed
directions and carries exactly the initial marks and all subsequently crossed edges. -/
theorem rowDrive_on_atom (H : LatticeMarks d) (n : ℕ) (z : Fin n → Dir d) (v : Fin n → JumpRow d)
    (ok : v ∈ pathAtom (latticeOld H) z) :
    rowDrive (latticeState 0 H) n v = latticeState (trail 0 (List.ofFn z)).1 (H ∪ (trail 0 (List.ofFn z)).2) := by
  induction n with
  | zero => simp [rowDrive,trail]
  | succ n ih =>
    let us := List.ofFn (fun j : Fin n => z j.castSucc)
    let prior := trail 0 us
    let u := z (Fin.last n)
    have word : List.ofFn z = us++[u] := by simpa only [List.concat_eq_append] using List.ofFn_succ' z
    have h := ih _ _ (atom_init ok)
    change rowDrive (latticeState 0 H) n _ = latticeState prior.1 (H ∪ prior.2) at h
    simp only [rowDrive,h]
    have last := ok (Fin.last n) (Set.mem_univ _)
    have pref : (List.ofFn z).take n = us := by rw [word]; simp [us]
    change v (Fin.last n) ∈ directionEvent (latticeOld H ((List.ofFn z).take n)) u at last
    rw [pref] at last
    rw [jump_on_direction _ _ _ _ last, word,trail_snoc]
    simp [prior,Finset.union_insert]

#print axioms jump_on_direction
#print axioms run_rowHistory
#print axioms rowDrive_on_atom
end ORRW.FreshLatticeSymmetry.NN
