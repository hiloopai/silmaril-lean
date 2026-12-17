module

public import Silmaril.SSA.KrishnaswamiBindRuns.Thread.PoolResumeMerge.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeRCong.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolSeq.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSyncRuns.lean
   Revision 952b94c28e596adacb74fd2256af33d816556940. See docs/ssa/ssa-v2/comparisons/run-cong-bind.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {Y Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

/-- **Two states with their reading.**  The pool `σ` is `ρ₁` beside `E` with `σ₂`, and `ρ₁` is `σ₁` followed by `d`; the pool
`σ'` is `ρ₁'` beside `E` with `σ₂`, and `ρ₁'` is `σ₁` followed by `d'`.  The pool `σ₁` beside the environment that goes on
with `d` is valid for `Mid`.  The first state knows `D`, which has `D₀`; the second knows `D'`, names of `D`.  No
run of `σ` comes to a fault; the names of both are known; and `t` may stop with a part of `Sp`. -/
structure SyncC (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y)
    (Mid : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)) (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (t : 𝔸)
    (D₀ D D' : Finset 𝔸) (σ σ' : Cfg 𝔸 S W Fml Y) (q : E.Q) (σ₁ : Cfg 𝔸 S W Fml Z)
    (ρ₁ ρ₁' σ₂ : Cfg 𝔸 S W Fml Y) (g₁ : Part 𝔸 W Fml) : Prop where
  /-- the names at the start are known -/
  sub : D₀ ⊆ D
  /-- the first pool goes on with `d` -/
  left : PRel (Cont d) NoRes σ₁ ρ₁
  /-- the second pool goes on with `d'` -/
  right : PRel (Cont d') NoRes σ₁ ρ₁'
  /-- the first pool, with the threads that have gone on -/
  jl : JRel sem E (D, σ, q) (D, ρ₁, (σ₂, g₁, q))
  /-- the second pool, with the same threads that have gone on -/
  jr : JRel sem E (D', σ', q) (D, ρ₁', (σ₂, g₁, q))
  /-- the reading is valid -/
  valid : Valid M sem (E.resume M sem d fun _ => False) Mid Sp t (D, σ₁, (σ₂, g₁, q))
  /-- no run of the first pool comes to a fault -/
  sound : Sound M sem E (D, σ, q)
  /-- the names of the first pool -/
  known : Known E D σ q
  /-- the names of the second pool -/
  known' : Known E D' σ' q
  /-- the id `t` is known -/
  id : t ∈ D
  /-- the thread `t` may stop with a part of `Sp` -/
  stop : t ∈ σ.pool.dom → StopOk sem Sp (σ.tok.val t)

/-- **The relation of the two pools that go on.**  Two states with a reading (`SyncC`).  With `b`, the
thread `t` is no thread of `σ₁`: it has gone on.  The flag `r` says whether a thread of `σ₁` is at `ret`.  The
second state has `J'`, an invariant of its runs. -/
inductive SyncV (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml Y)
    [MulAction (FinPerm 𝔸) E.Q] (d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y)
    (Mid : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)) (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (t : 𝔸)
    (D₀ : Finset 𝔸) (J' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Prop) (b r : Prop) :
    Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Prop
  | mk {D D' : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Y} {q : E.Q} {σ₁ : Cfg 𝔸 S W Fml Z}
      {ρ₁ ρ₁' σ₂ : Cfg 𝔸 S W Fml Y} {g₁ : Part 𝔸 W Fml} :
      SyncC M sem E d d' Mid Sp t D₀ D D' σ σ' q σ₁ ρ₁ ρ₁' σ₂ g₁ → (b → t ∉ σ₁.pool.dom) →
      (r ↔ ∃ s y p, σ₁.pool.val s = some (Tree.ret y, p)) → J' (D', σ', q) →
      SyncV M sem E d d' Mid Sp t D₀ J' b r (D, σ, q) (D', σ', q)

end Pool

end SSA

namespace SSA.SC.Pool

export _root_.SSA.Pool (SyncC SyncV)

namespace SyncC
export _root_.SSA.Pool.SyncC (mk sub left right jl jr valid sound known known' id stop rec)
end SyncC

namespace SyncV
export _root_.SSA.Pool.SyncV (mk rec)
end SyncV

end SSA.SC.Pool
