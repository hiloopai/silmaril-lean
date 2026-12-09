module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Smt.Reflection.Defs
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Projection.Scoped.GuardValue.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.GuardJoin

open Core Core.Dynamics Preexec WitnessSmt RankedReplay
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}

/-- Runtime supplies for the occurrence replay, excluding leaf action IDs
and branch activity. The UID supply is common to leaves and virtual nodes. -/
structure Inputs where
  uid : CoreAdapter.Path → Option Nat
  underLimit : Bool
  pureExpand : CoreAdapter.Path → CoreAdapter.Path → TypedProfile.Pure → Option TypedProfile.Pure

/-- Derive IDs from the ranked owner/path inventory, not by zipping the
producer's output with an expected row list. Include inactive positions;
separate the initializer namespace from the reader/prefix namespace. -/
def occurrenceId (a : Ranked.Projection q slot) (root : Branch.PathRoot) (path : CoreAdapter.Path) : Option Nat :=
  if (root,path) == (.initializer,Stage.path .create) then some 0 else
    ((List.finRange (a.rows.length+1)).find? (fun r => a.path r == (root,path))).map rankId

def emitted (a : Ranked.Projection q slot) (u : Inputs) (k : Nat) : Option Nat :=
  ((List.finRange (a.rows.length+1)).find? fun r =>
    let (root,p) := a.path r
    root == .reader && u.uid p == some k).map rankId

def inputs (a : Ranked.Projection q slot) (u : Inputs) : Producer.Scoped.GuardInputs :=
  ⟨⟨u.uid,emitted a u,fun _ => none⟩,occurrenceId a .initializer,u.underLimit,u.pureExpand⟩

/-- Read the selected writer's scalar operand in the *fixed* slot table.
A selector pointing at Create or a non-scalar write supplies no value. -/
def selectedRead (g : Checked a l tid) (z : Choices (ids (preexec a l tid)).length) : Option Int :=
  g.values.storePayload (z.rf (g.rankVertex a.guardRank))

/-- Static ordinary IDs (the initializer store is not a body action),
including both arm slots, with their mask from the ranked carrier. -/
def inventory (a : Ranked.Projection q slot) (tid : Nat) : List (Nat × Bool) :=
  ((List.finRange a.rows.length).map Fin.succ).map fun r => (rankId r, (a.fixed tid).active r)

def run (g : Checked a l tid) (z : Choices (ids (preexec a l tid)).length) (u : Inputs) (n : Nat) :
    Option (Producer.Scoped.Result p n q.source) := do
  let read ← selectedRead g z
  Producer.Scoped.buildFromRead q.body.spine (inputs a u) n l.named.observed.lo l.named.observed.hi (.specified read)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.GuardJoin
