module

public import Silmaril.SSA.Krishnaswami.Thread.Total.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.Total

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Total.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Machine

/-! ## Runs of a node -/

section Node

variable {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X]

/-- A run of a node that diverges takes a step of the action. -/
theorem diverges_node_act {a : S.Act} {κ : S.R a → Tree S.R X} {w : W}
    (h : M.Diverges (Tree.node a κ) w) :
    ∃ B b w', M.ActStep a w B b w' ∧ M.Diverges (κ b) w' :=
  proof_diverges_node_act h

/-- A run of a node that is blocked: the action has no outcome, or it takes a step. -/
theorem blocked_node_act {a : S.Act} {κ : S.R a → Tree S.R X} {w : W}
    (h : M.Blocked (Tree.node a κ) w) :
    M.step a w = some ∅ ∨ ∃ B b w', M.ActStep a w B b w' ∧ M.Blocked (κ b) w' :=
  proof_blocked_node_act h

/-- `ret x` is not blocked. -/
theorem not_blocked_ret' {x : X} {w : W} : ¬ M.Blocked (Tree.ret x : Tree S.R X) w :=
  proof_not_blocked_ret'

end Node

variable {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {tot : Prop} {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}
  {ρ : Type*} {Sf : ρ → SafeRel 𝔸 S W Fml X} {lt : ρ → ρ → Prop}
  {𝒬 : Set (X × Part 𝔸 W Fml)} {D : Finset 𝔸} {σ : St 𝔸 S X}
  {k : W} {Qa Rl : 𝔸 → Fml} {P : Thr 𝔸 → Part 𝔸 W Fml} {Rp : 𝔸 → Part 𝔸 W Fml}
  {xT xL : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml} {Rk : Thr 𝔸 → ρ} {Ob : Thr 𝔸 → Finset ℕ} {μ : Multiset ρ}

/-! ## No deadlock -/

/-- In the total mode a thread that has ended holds no lock. -/
theorem GoodAt.ob_of_ended (hSt : M.Stages tot sem lvl Sf lt) (htot : tot)
    (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) {j : Thr 𝔸}
    {t : Tree (thrSig 𝔸 S).R X} (ht : σ.tree j = some t) (he : Ended t) : Ob j = ∅ :=
  GoodAt.proof_ob_of_ended hSt htot hG ht he

/-- In the total mode a thread that has not ended and is not enabled waits for something whose
level is below. -/
theorem GoodAt.waits (hSt : M.Stages tot sem lvl Sf lt) (htot : tot)
    (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) {i : Thr 𝔸}
    {t : Tree (thrSig 𝔸 S).R X} (ht : σ.tree i = some t) (hne : ¬ Ended t)
    (hnen : ¬ σ.EnabledT t) :
    ∃ n, Below n (thrLvl lvl Qa i) (Ob i) ∧ Awaited lvl σ Qa Ob n :=
  GoodAt.proof_waits hSt htot hG ht hne hnen

/-- No deadlock: in the total mode a good state that is not done has an enabled thread.  If it
had none, the levels of what the threads wait for would go down for ever. -/
theorem GoodAt.enabled_nonempty (hSt : M.Stages tot sem lvl Sf lt) (htot : tot)
    (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) (hnd : ¬ ∃ x, σ.Done x) :
    σ.enabled.Nonempty :=
  GoodAt.proof_enabled_nonempty hSt htot hG hnd

/-! ## One turn is total -/

/-- A step that is checked does not diverge and is not blocked. -/
theorem retIf_total {p : Prop} {σ' : St 𝔸 S X} {w : W} :
    ¬ M.withSched.Diverges ((retIf p σ').bind fun σ' =>
        (Tree.ret (Sum.inr σ') : Tree (schedSig 𝔸 S).R (X ⊕ St 𝔸 S X))) w ∧
      ¬ M.withSched.Blocked ((retIf p σ').bind fun σ' =>
        (Tree.ret (Sum.inr σ') : Tree (schedSig 𝔸 S).R (X ⊕ St 𝔸 S X))) w :=
  proof_retIf_total

/-- A node all of whose subtrees are `ret` does not diverge, and it is blocked only at once. -/
theorem node_ret_total {Y : Type u} [Nominal 𝔸 Y] {a : (schedSig 𝔸 S).Act}
    {f : (schedSig 𝔸 S).R a → Y} {w : W} (hne : M.withSched.step a w ≠ some ∅) :
    ¬ M.withSched.Diverges (Tree.node a fun b => Tree.ret (f b)) w ∧
      ¬ M.withSched.Blocked (Tree.node a fun b => Tree.ret (f b)) w :=
  proof_node_ret_total hne

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
/-- `fresh` has an outcome. -/
theorem fresh_ne_empty (w : W) :
    M.withSched.step ⟨.inr .fresh, PUnit.unit⟩ w ≠ some ∅ :=
  proof_fresh_ne_empty w

/-- The turn of a thread at an action of the model that has an outcome. -/
theorem turn_base_total {i : Thr 𝔸} {k₀ : S.Kind} {v : S.Arg k₀}
    {κ : (thrSig 𝔸 S).R ⟨.inl k₀, v⟩ → Tree (thrSig 𝔸 S).R X}
    (ht : σ.tree i = some (Tree.node ⟨.inl k₀, v⟩ κ)) {w : W}
    (hne : M.step ⟨k₀, v⟩ w ≠ some ∅) :
    ¬ M.withSched.Diverges ((SSA.step σ i).bind fun σ' =>
        (Tree.ret (Sum.inr σ') : Tree (schedSig 𝔸 S).R (X ⊕ St 𝔸 S X))) w ∧
      ¬ M.withSched.Blocked ((SSA.step σ i).bind fun σ' =>
        (Tree.ret (Sum.inr σ') : Tree (schedSig 𝔸 S).R (X ⊕ St 𝔸 S X))) w :=
  proof_turn_base_total ht hne

/-- In the total mode the turn of an enabled thread does not diverge and is not blocked. -/
theorem GoodAt.turn_total (hSt : M.Stages tot sem lvl Sf lt) (htot : tot)
    (hG : GoodAt tot sem lvl Sf 𝒬 D σ k Qa Rl P Rp xT xL τ Rk Ob) {i : Thr 𝔸}
    (hen : σ.Enabled i) {g w : W} (hj : Join k g w) :
    ¬ M.withSched.Diverges ((SSA.step σ i).bind fun σ' =>
        (Tree.ret (Sum.inr σ') : Tree (schedSig 𝔸 S).R (X ⊕ St 𝔸 S X))) w ∧
      ¬ M.withSched.Blocked ((SSA.step σ i).bind fun σ' =>
        (Tree.ret (Sum.inr σ') : Tree (schedSig 𝔸 S).R (X ⊕ St 𝔸 S X))) w :=
  GoodAt.proof_turn_total hSt htot hG hen hj

/-- In the total mode one turn of the loop does not diverge and is not blocked. -/
theorem GoodPool.body_total (hSt : M.Stages tot sem lvl Sf lt) (htot : tot)
    (hG : GoodPool tot sem lvl Sf 𝒬 μ D σ k) {g w : W} (hj : Join k g w) :
    ¬ M.withSched.Diverges (body σ) w ∧ ¬ M.withSched.Blocked (body σ) w :=
  GoodPool.proof_body_total hSt htot hG hj

/-! ## The theorem -/

/-- In the total mode, if the family is well founded, `run` of a good state does not diverge and is
not blocked: no run is infinite, and no run ends in a deadlock. -/
theorem GoodPool.run_total (hSt : M.Stages tot sem lvl Sf lt) (htot : tot) (hlt : WellFounded lt)
    (hE : M.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) (hG : GoodPool tot sem lvl Sf 𝒬 μ D σ k)
    {g w : W} (hj : Join k g w) :
    ¬ M.withSched.Diverges (run σ) w ∧ ¬ M.withSched.Blocked (run σ) w :=
  GoodPool.proof_run_total hSt htot hlt hE hW1 hG hj

/-- (9.3) In the total mode, if the main thread is in the least relation with each part of `Pre` and
no token, at the top level and with no lock, the program of the pool has the total triple
`Pre ⟶↓ plus 𝒬`: no run faults, no run is infinite, no run ends in a deadlock, and at an exit every
thread has ended and the main thread has its postcondition. -/
theorem run_tripleTotal [Nonempty Fml] (htot : tot) (hE : M.Equivariant)
    (hW1 : NomSepAlg.W1 𝔸 W) {s𝒬 : Finset 𝔸} (h𝒬 : Supports (↑s𝒬 : Set 𝔸) 𝒬) {Pre : Set W}
    {c : Tree (thrSig 𝔸 S).R X}
    (H : ∀ h ∈ Pre, ∃ D, supp h ⊆ D ∧
      M.SafeTot tot sem lvl (retPost tot 𝒬) (fun _ _ => ∅) D c ((h, emp) : Part 𝔸 W Fml) ⊤ ∅) :
    M.withSched.TripleTotal (run (St.init c)) Pre (plus 𝒬) :=
  proof_run_tripleTotal htot hE hW1 h𝒬 H

end Machine

end SSA
