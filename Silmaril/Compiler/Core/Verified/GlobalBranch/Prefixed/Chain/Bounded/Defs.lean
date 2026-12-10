module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded.Depth.Defs
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.GuardJoin.Occurrence.Defs
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Complete.ReaderFrame.Defs
public import Silmaril.Compiler.Core.Verified.GlobalReader.Initializer.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Bounded

open Core CoreAdapter Core.Dynamics Continuation BodyRead.Wrapper
open Producer Generic.GuardJoin.Occurrence
open Silmaril.Compiler.Core.Verified.GlobalReader

def branch (f : ReaderFrame.Frame) : Body :=
  .mk f.branchAnn (.sseq f.branchPat f.cmp (.mk f.testAnn (.sseq f.testPat f.test
    (.mk f.ifAnn (.if_ f.condition f.yes f.no)))))

/-- Inspect the actual terminal syntax. Neither a lookup result nor a
depth decision, UID, saved body or cache is supplied by the caller. -/
structure Terminal (b : Body) (n : Nat) where
  frame : ReaderFrame.Frame
  ctl : BodyRead.Wrapper.Control
  inner : Body
  parsed : ReaderFrame.split b = some frame
  wrapper : splitBody (.mk frame.wrapAnn (.sseq frame.wrapPat frame.ret frame.save)) = some (ctl,inner)
  label : ctl.saveLabel.key = ctl.runLabel.key
  formal : ctl.saved.key = ctl.returned.key
  prelude : plain (n+4) (branch frame) = true
  result : plain (n+4) inner = true

def inspect (b : Body) (n : Nat) : Option (Terminal b n) := do
  let ⟨f,hf⟩ ← (ReaderFrame.split b).attach
  let ⟨(c,inner),hc⟩ ← (splitBody (.mk f.wrapAnn (.sseq f.wrapPat f.ret f.save))).attach
  if h : c.saveLabel.key = c.runLabel.key ∧ c.saved.key = c.returned.key ∧
      plain (n+4) (branch f) = true ∧ plain (n+4) inner = true then
    some ⟨f,c,inner,hf,hc,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
  else none

variable {p : TypedProfile.FileProjection} {fuel n : Nat} (q : Selected p fuel)

abbrev EndOf (q : Selected p fuel) (n : Nat) := Terminal q.body.spine.reader.source n

def entries (a : EndOf q n) : Inline.Entries :=
  Inline.registered a.ctl (pathCode (q.body.spine.readerPath ++ [0,1,0,1]))
    (pathCode (q.body.spine.readerPath ++ [1]))

def walkFuel (n : Nat) := n + 6 + q.body.spine.stores.length

/-- The depth guard used by the source replay. There is no implicit
charge for selecting the procedure or traversing a strong sequence. -/
def register (a : EndOf q n) (d : Nat) (s : Stack) : Option Inline.Entries :=
  Inline.reader uid (enter d s (.run a.ctl.runLabel)).isSome (walkFuel q n)
    q.body.spine.readerPath q.body.spine.reader.source

/-- The saved target and the actual reader-entry frame survive the
checked prefix. The argument here has already been evaluated. -/
structure Registered (a : EndOf q n) : Prop where
  owner : Inline.findLabel a.ctl.runLabel (walkFuel q n) q.source =
    some (some ([a.ctl.saved], a.ctl.savedBody (.loaded .integer : BaseType)))
  raw : saves q.body.raw = [(a.ctl.saveLabel, [a.ctl.saved], a.ctl.savedBody ())]
  jump : ∀ (fallback : Labels) (v : Val) (env : Env),
    jumpDestination fallback a.ctl.runLabel [v] env q.stack =
      .ok (.effectExpr (a.ctl.savedBody ()) (extendEnv [(a.ctl.saved,v)] env), q.stack)
  registered : register q a pinned [] = some (entries q a)
  typed : sites q.body.budget [] q.source = some q.body.rows
  erased : sites q.body.budget [] q.body.raw = some q.body.rows
  inventory : q.body.rows = q.body.spine.stores.map (fun (path,_) => (path,.pos,.store .na)) ++
    (ReaderRows q.body.spine.reader).map (fun r => (q.body.spine.readerPath ++ r.1,r.2))

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Bounded
