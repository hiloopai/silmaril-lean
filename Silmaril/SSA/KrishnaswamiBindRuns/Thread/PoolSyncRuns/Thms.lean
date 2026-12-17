module

public import Silmaril.SSA.KrishnaswamiBindRuns.Thread.PoolSyncRuns.Defs
import Silmaril.Proofs.SSA.KrishnaswamiBindRuns.Thread.PoolSyncRuns

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSyncRuns.lean
   Revision 952b94c28e596adacb74fd2256af33d816556940. See docs/ssa/ssa-v2/comparisons/run-cong-bind.md. -/

public section

universe u

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {Y Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

/-! ## Fewer names known -/

section Fewer

variable {E : Env 𝔸 W Fml Y} {D D' : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] in
/-- A run from more names known is a run from fewer, to a state that knows fewer. -/
theorem reach_fewer (hsub : D' ⊆ D) {D₂ : Finset 𝔸} {σ₂ : Cfg 𝔸 S W Fml Y} {q₂ : E.Q}
    (hr : (sys M sem E).Reach (D, σ, q) (D₂, σ₂, q₂)) :
    ∃ D₂', D₂' ⊆ D₂ ∧ (sys M sem E).Reach (D', σ, q) (D₂', σ₂, q₂) :=
  proof_reach_fewer hsub hr

/-- A pool that is stuck with more names known is stuck with fewer, if they have its names. -/
theorem StuckAt.fewer [MulAction (FinPerm 𝔸) E.Q] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D' σ q) (hsub : D' ⊆ D) {q' : E.Q} (hs : StuckAt M sem E D σ q q') :
    StuckAt M sem E D' σ q q' :=
  StuckAt.proof_fewer hW hE hsem hK hsub hs

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] in
/-- **Two pools in a relation that is kept until they are in the order, with fewer names.**
`PoolLe.of_until`, where the second of two states in `Sw` knows names of the first, and not all. -/
theorem PoolLe.of_until_sub
    {R Sw : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Prop}
    (h : (sys M sem E).Until (sys M sem E) R Sw)
    (hq : ∀ u v, R u v → v.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → v.2.1 = u.2.1))
    (hSw : ∀ u v, Sw u v → v.1 ⊆ u.1 ∧ v.2.2 = u.2.2 ∧ PoolLe M sem E u.1 u.2.1 v.2.1 u.2.2)
    {σ' : Cfg 𝔸 S W Fml Y} (hR : R (D, σ, q) (D', σ', q)) :
    (∀ σf q', Ends M sem E D σ q σf q' → Ends M sem E D' σ' q σf q') ∧
      (∀ q', Covers M sem E D σ q q' → Covers M sem E D' σ' q q') ∧
      (∀ q', DivAt M sem E D σ q q' → DivAt M sem E D' σ' q q') ∧
      (Infs M sem E D σ q → Infs M sem E D' σ' q) :=
  PoolLe.proof_of_until_sub h hq hSw hR

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
/-- What a state of the pool `σ` beside `E`, in the relation with a state of `σ₁` beside `E` with `σ₂`, has. -/
theorem JRel.inv {D₁ : Finset 𝔸} {σ₁ σ₂ : Cfg 𝔸 S W Fml Y} {g₁ : Part 𝔸 W Fml} {q₁ : E.Q}
    (h : JRel sem E (D, σ, q) (D₁, σ₁, (σ₂, g₁, q₁))) :
    q₁ = q ∧ Split σ σ₁ σ₂ ∧ BigJoin (σ₂.part (E.part q)) σ₂.slots g₁ ∧
      Fits sem σ (E.part q) ∧ D ⊆ D₁ ∧ σ₂.pool.dom ∪ σ₂.out.dom ⊆ D₁ :=
  JRel.proof_inv h

end Fewer

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- Two pools that go on after a pool with no thread are the same. -/
theorem cont_eq_of_empty {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y} {σ₁ : Cfg 𝔸 S W Fml Z}
    {ρ ρ' : Cfg 𝔸 S W Fml Y} (h : PRel (Cont d) NoRes σ₁ ρ) (h' : PRel (Cont d') NoRes σ₁ ρ')
    (he : σ₁.pool.dom = ∅) : ρ' = ρ :=
  proof_cont_eq_of_empty h h' he

/-! ## The two pools, with their reading -/

section Sync

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y}
  {Mid : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {t : 𝔸}
  {D₀ : Finset 𝔸}

namespace SyncC

variable {D D' : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Y} {q : E.Q} {σ₁ : Cfg 𝔸 S W Fml Z}
  {ρ₁ ρ₁' σ₂ : Cfg 𝔸 S W Fml Y} {g₁ : Part 𝔸 W Fml}

/-- The two pools have the same threads. -/
theorem pool_dom (h : SyncC M sem E d d' Mid Sp t D₀ D D' σ σ' q σ₁ ρ₁ ρ₁' σ₂ g₁) :
    σ'.pool.dom = σ.pool.dom :=
  proof_pool_dom h

/-- Two pools with no thread are the same. -/
theorem eq_of_empty (h : SyncC M sem E d d' Mid Sp t D₀ D D' σ σ' q σ₁ ρ₁ ρ₁' σ₂ g₁)
    (he : σ.pool.dom = ∅) : σ' = σ :=
  proof_eq_of_empty h he

end SyncC

variable {J' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Prop} {b r : Prop}
  {u v : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}

theorem SyncV.q_eq (h : SyncV M sem E d d' Mid Sp t D₀ J' b r u v) : v.2.2 = u.2.2 :=
  SyncV.proof_q_eq h

theorem SyncV.pool_ne (h : SyncV M sem E d d' Mid Sp t D₀ J' b r u v)
    (hne : u.2.1.pool.dom ≠ ∅) : v.2.1.pool.dom ≠ ∅ :=
  SyncV.proof_pool_ne h hne

theorem SyncV.eq_of_empty (h : SyncV M sem E d d' Mid Sp t D₀ J' b r u v)
    (he : u.2.1.pool.dom = ∅) : v.2.1 = u.2.1 :=
  SyncV.proof_eq_of_empty h he

/-- **The two pools take the same steps, beside the same moves, until a thread of `σ₁` is at `ret`.**  A
transition of the first is read beside the environment that goes on (`rsplit_step`, `rsplit_move`), and the
transition of the reading is put together with `d'` (`rmerge_step`, `rmerge_move`). -/
theorem syncV_until (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hJ' : ∀ u u', J' u → (sys M sem E).tr u u' → J' u') :
    (sys M sem E).Until (sys M sem E) (SyncV M sem E d d' Mid Sp t D₀ J' b False)
      (SyncV M sem E d d' Mid Sp t D₀ J' b True) :=
  proof_syncV_until hW hM hJ'

/-- **A dead state.**  If the pool that goes on with `d` is dead beside `E`, so is the pool that goes on
with `d'`: a step and a move of the second are a step and a move of the first, and a dead state is dead
with the names that the second knows (`dead_names`). -/
theorem SyncV.dead (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hR : SyncV M sem E d d' Mid Sp t D₀ J' b False u v) (hd : (sys M sem E).Dead u) :
    (sys M sem E).Dead v :=
  SyncV.proof_dead hW hM hE hsem hR hd

/-! ## Once `t` has gone on -/

/-- Once `t` has gone on, no thread of `σ₁` is at `ret`: it would be `t`. -/
theorem SyncV.sw_gone (h : SyncV M sem E d d' Mid Sp t D₀ J' True True u v) : False :=
  SyncV.proof_sw_gone h

variable {D D' : Finset 𝔸} {σ σ' τ : Cfg 𝔸 S W Fml Y} {q : E.Q}

/-- **Once `t` has gone on, the two pools are in the order**: the four clauses. -/
theorem SyncV.poolLe_gone (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (h : SyncV M sem E d d' Mid Sp t D₀ (fun _ => True) True False (D, σ, q) (D, τ, q)) :
    PoolLe M sem E D σ τ q :=
  SyncV.proof_poolLe_gone hW hM h

/-- **Once `t` has gone on**: the fifth clause. -/
theorem SyncV.stuck_gone (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : SyncV M sem E d d' Mid Sp t D₀ (fun _ => True) True False (D, σ, q) (D, τ, q))
    {q' : E.Q} (hs : StuckAt M sem E D σ q q') : StuckAt M sem E D τ q q' :=
  SyncV.proof_stuck_gone hW hM hE hsem h hs

/-! ## The switch -/

/-- **Where `t` is at `ret` in `σ₁`.**  The thread `t` is at `ret y` with a part `r`, and `(y, r)` is in `Mid`.  In `σ` it is at
`d y`, and in `σ'` at `d' y`.  The result goes on: the pool `σ`, and the pool `σ'` with `d y` for `t`, have a reading in
which `t` has gone on and no thread is at `ret`. -/
theorem SyncV.gone
    (h : SyncV M sem E d d' Mid Sp t D₀ J' False True (D, σ, q) (D', σ', q)) :
    ∃ y r, (y, r) ∈ Mid D ∧
      Supports (↑D : Set 𝔸) (Tree.ret y : Tree (thrSigF 𝔸 Fml S).R Z) ∧
      σ.pool.val t = some (d y, r) ∧ σ'.pool.val t = some (d' y, r) ∧
      σ'.tok.val t = σ.tok.val t ∧ Fits sem (σ'.setThr t (d y) r) (E.part q) ∧
      SyncV M sem E d d' Mid Sp t D₀ (fun _ => True) True False (D, σ, q)
        (D, σ'.setThr t (d y) r, q) :=
  SyncV.proof_gone h

/-- **The switch.**  The thread `t` is at `ret y` in `σ₁`, and `d y ≤ d' y` on runs at its part.  The pool `σ` takes the
steps of `σ'` with `d y` for `t`, in which `t` has gone on (`SyncV.poolLe_gone`, `SyncV.stuck_gone`); that pool has the
invariant, back along the order from `σ'` (`ShowsLeS.sound_back`); and (P3) puts `d' y` for `d y`.  The order is with
the names of the first state. -/
theorem SyncV.switch (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hle : ∀ D z r, D₀ ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) → (z, r) ∈ Mid D →
      LeR M sem Sp D (d z) (d' z) r)
    (h : SyncV M sem E d d' Mid Sp t D₀ (Sound M sem E) False True (D, σ, q) (D', σ', q)) :
    PoolLe M sem E D σ σ' q ∧ ∀ q', StuckAt M sem E D σ q q' → StuckAt M sem E D σ' q q' :=
  SyncV.proof_switch hW hM hE hI hsem hle h

/-! ## The five clauses -/

/-- **Two pools that go on with two continuations, after a pool that is valid on runs: the five
clauses.**  The two states have a reading (`SyncC`) and know the same names.  At a result `(z, r)` of `Mid`,
`d z ≤ d' z` on runs.  No run of the second pool comes to a fault. -/
theorem SyncC.poolLeR (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hle : ∀ D z r, D₀ ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) → (z, r) ∈ Mid D →
      LeR M sem Sp D (d z) (d' z) r)
    {σ₁ : Cfg 𝔸 S W Fml Z} {ρ₁ ρ₁' σ₂ : Cfg 𝔸 S W Fml Y} {g₁ : Part 𝔸 W Fml}
    (hC : SyncC M sem E d d' Mid Sp t D₀ D D σ σ' q σ₁ ρ₁ ρ₁' σ₂ g₁)
    (hG' : Sound M sem E (D, σ', q)) : PoolLeR M sem E D σ σ' q :=
  SyncC.proof_poolLeR hW hM hE hI hsem hle hC hG'

end Sync

end Pool

end SSA

namespace SSA.SC.Pool

export _root_.SSA.Pool (reach_fewer cont_eq_of_empty syncV_until)

namespace StuckAt
export _root_.SSA.Pool.StuckAt (fewer)
end StuckAt

namespace PoolLe
export _root_.SSA.Pool.PoolLe (of_until_sub)
end PoolLe

namespace JRel
export _root_.SSA.Pool.JRel (inv)
end JRel

namespace SyncC
export _root_.SSA.Pool.SyncC (pool_dom eq_of_empty poolLeR)
end SyncC

namespace SyncV
export _root_.SSA.Pool.SyncV (q_eq pool_ne eq_of_empty dead sw_gone poolLe_gone stuck_gone gone switch)
end SyncV

end SSA.SC.Pool
