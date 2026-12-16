module

public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolFork.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiRoLaws.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed6.Thms
public import Silmaril.SSA.Krishnaswami.Thread.TEq.Thms

/-!
**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §4.11
at `1df3cb17934d33043540b19d20eeca6dc938c1b3`. See `NOTICES/KrishnaswamiSSA`.
Silmaril's concrete instance of the third-thread obstruction to deriving
soundness of the intermediate pool from the validity of two replacements.
-/

@[expose] public section
noncomputable section

namespace SSA.Refinement.IntermediateFault

open Nom SepAlg Pool
open scoped ProdAlg Pointwise

/-- Krishnaswami's single exclusive base token. Independent of thread tokens. -/
abbrev World := Machine.DetCounter.Tok.{0}
abbrev Resource := Part ℕ World PUnit

local instance tokens : SepAlg (Tok ℕ PUnit) :=
  (inferInstance : NomSepAlg ℕ (Tok ℕ PUnit)).toSepAlg

local instance parts : SepAlg Resource :=
  (inferInstance : NomSepAlg ℕ Resource).toSepAlg

inductive Op
  | spend
  | skip

abbrev sig : ActSig where
  Kind := Op
  Arg _ := PUnit
  Ret _ := PUnit

/-- Spend requires ownership. It can retain or discard the token.
Skip preserves any state. Neither action allocates names. -/
def machine : Machine ℕ sig World where
  step a w := match a.kind, w with
    | .spend, .absent => none
    | .spend, .held => some {o | ∃ w', o = Res.mk ∅ (.unit, w')}
    | .skip, _ => some {Res.mk ∅ (.unit, w)}

def owned : Resource := (.held, emp)

/-- The handle's formula permits either deposit. -/
def sem (_ : PUnit.{1}) : Set Resource := {owned, emp}

abbrev Program := Tree (thrSigF ℕ PUnit sig).R PUnit
abbrev Config := Cfg ℕ sig World PUnit PUnit

def call (k : Op) (c : Program) : Program :=
  Tree.node ⟨.inl k, .unit⟩ fun _ => c

abbrev child := Machine.stopTree ℕ PUnit sig PUnit
abbrev done : Program := Tree.ret .unit

/-- Thread 0 will need the token after joining thread 1. -/
def receiver : Program := Tree.node ⟨.inr .join, (1 : ℕ)⟩ fun _ => call .spend done

abbrev handle : Resource := hdl World 1 PUnit.unit
abbrev idle := Pool.Env.still PUnit (emp : Resource)
def names : Finset ℕ := {0, 1, 2}

/-- The receiver has the handle, the child has the base token and the run
token, and a third live entry is about to return. The outbox is empty. -/
def original : Config :=
  let σ := Cfg.closed 1 child owned
  let τ := (σ.withTbl (σ.toTbl.thIns 1 (.unit, .running))).setTok 1 .unit
  (τ.setThr 0 receiver handle).setThr 2 done emp

/-- First replacement. The receiver is unchanged. -/
def middle := original.setThr 1 (call .spend child) owned

/-- Second replacement. A state-preserving action precedes the return. -/
def target := middle.setThr 2 (call .skip done) emp

/-- The child has spent its base token but retains its independent run token. -/
def discarded := original.setThr 1 child emp

/-- Record a deposit, consuming the run token but keeping the handle live. -/
def deposit (σ : Config) (p : Resource) : Config :=
  ((σ.withTbl (σ.toTbl.thIns 1 (.unit, .stopped p))).dropThr 1).dropTok 1

/-- The receiver consumes the handle and proceeds with the deposited part. -/
def collect (σ : Config) (p : Resource) : Config :=
  (σ.withTbl (σ.toTbl.thDel 1)).setThr 0 (call .spend done) p

/-- The configuration just before the receiver faults. -/
def exposed := collect (deposit discarded emp) emp

end SSA.Refinement.IntermediateFault
