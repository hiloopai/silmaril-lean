module

public import Silmaril.SSA.GuardedLiberalJoin.Defs
public import Silmaril.SSA.LiberalJoinCounterexample.Thms

/-! Detach can expose a formula with a private name even when its only payload is empty.
Independent Silmaril extension of Neel Krishnaswami's ssa-v2, refinement §4.15.
See NOTICES/KrishnaswamiSSA and tests/ssa/guarded-liberal-join/README.md. -/

@[expose] public section

namespace SSA.GuardedLiberalJoin.Detach

open Pool Nom SepAlg
open SC.Pool (stripTok LibSt)
open LiberalJoinCounterexample (S M Resource Config D outside orphan resourceAlg)
open scoped ProdAlg Pointwise
attribute [local instance] resourceAlg

noncomputable section

/-- An independent interpretation of standard syntax. Every formula admits exactly emp. -/
def interp (_ : Std.Fml ℕ) : Set Resource := {emp}
/-- Handle of t with a formula naming i. -/
def key (i t : ℕ) : Resource := hdl _ t (orphan i)

/-- The permission is marked and consumes the handle without learning or making names. -/
abbrev env : Pool.Env ℕ (Heap ℕ) (Std.Fml ℕ) Unit where
  Q := Option (ℕ × ℕ)
  part q := match q with
    | some (i, t) => key i t
    | none => emp
  move q B N l acc q' := ∃ i t, q = some (i, t) ∧ B = ∅ ∧ N = ∅ ∧
    l = .node (.detach t) ∧ acc = true ∧ q' = none

abbrev liberal := SC.Pool.Env.liberal M interp env (fun _ => False)
/-- The public entry has a formula naming 0. The key of the entry is 1. -/
def table : Tbl ℕ (Heap ℕ) (Std.Fml ℕ) := ⟨FMap.empty, FMap.single 1 (orphan 0, .running)⟩
def tree : Tree (thrSigF ℕ (Std.Fml ℕ) S).R Unit :=
  Tree.node ⟨.inr .detach, (1 : ℕ)⟩ fun _ => Tree.ret ()

def q (byEnv : Bool) : env.Q := if byEnv then some (0, 1) else none
/-- Exactly one of the thread and observer owns the handle. The pool has the run token. -/
def cfg (byEnv : Bool) : Config :=
  Cfg.one table 1 (if byEnv then Tree.ret () else tree) (env.part (q (!byEnv))) (some (orphan 0))

/-- Empty old pool with private keys P. At P empty this is exactly LibSt.start. -/
def inner (P : Finset ℕ) (b : Bool) : LibSt ℕ S (Heap ℕ) (Std.Fml ℕ) Unit env.Q :=
  { LibSt.start S Unit (env.part (q b)) (q b) with priv := P }

def before (P : Finset ℕ) (b : Bool) : Source S env := (D, cfg b, inner P b)
def target (b : Bool) : Target S env := (D, cfg b, q b)
/-- Detach leaves the run token, erases the entry and consumes the handle. -/
def nextCfg (b : Bool) : Config :=
  if b then (cfg true).withTbl (table.thDel 1)
  else ((cfg false).withTbl (table.thDel 1)).setThr 1 (Tree.ret ()) emp
def after (P : Finset ℕ) (b : Bool) : Source S env := (D, nextCfg b, inner P false)

/-- The heap is empty. The handle and run token share a key and formula. -/
def whole : Resource := (emp, (key 0 1).2.1, FMap.empty, (runTok (Heap ℕ) 1 (orphan 0)).2.2.2)

end

end SSA.GuardedLiberalJoin.Detach
