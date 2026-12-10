module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded.Replay.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Bounded.Calls

open Core CoreAdapter Continuation ActionCache Generic.GuardJoin Occurrence
open TypedProfile (Pure)

/-- Library and substitution budget for the existing atomic-argument replay. -/
structure Library (p : TypedProfile.FileProjection) where
  runtime : Codec.Document
  digest : Digest
  fuel : Nat
  commit : runtime.commit = TypedProfile.commit

variable {p : TypedProfile.FileProjection} (lib : Library p)

def expand (permission : Path → Path → Bool) :=
  Taint.Inline.expand p.file lib.runtime.file (fun e o b x => some (binder lib.digest e o b x))
    permission lib.fuel

structure Call where
  effect : Path
  occurrence : Path
  ann : List Annot
  ty : BaseType
  name : Core.Name Sym
  args : List Pure
  stack : Stack

def Call.expr (c : Call) : Pure := .mk c.ann c.ty (.call c.name c.args)
def Call.push (c : Call) := enter pinned c.stack (.call c.name)

/-- One registered pure body, including the exact expansion that was
traversed. Successful expansion checks atomic actuals and arity. -/
structure Entry where
  call : Call
  inside : Stack
  body : Pure
  charged : call.push = some inside
  expanded : expand lib (fun _ _ => call.push.isSome) call.effect call.occurrence call.expr = some body

inductive Failure where
  | traversalFuel | unsupported | expansion | cutoff | alias | visits
  deriving Repr

abbrev Scan := Except Failure (List (Entry lib))

def one (c : Call) : Except Failure (Entry lib) := do
  let some ⟨t,ht⟩ := c.push.attach | throw .cutoff
  let some ⟨x,hx⟩ := (expand lib (fun _ _ => c.push.isSome) c.effect c.occurrence c.expr).attach |
    throw .expansion
  return ⟨c,t,x,ht,hx⟩

/-- Check every alternative. Only a substituted call body receives the
incremented stack. Siblings retain the original one. A PEimpl constant
has different expansion rules and is outside this grammar. -/
def descend (e : Path) : Nat → Stack → Path → Pure → Scan lib
  | 0, _, _, _ => throw .traversalFuel
  | n+1, s, o, .mk ann ty node => do
    let children := fun (xs : List Pure) => do
      let rows ← xs.zipIdx.mapM fun (x,i) => descend e n s (child o i) x
      pure rows.flatten
    match node with
    | .sym _ | .val _ | .undef .. | .error .. => return []
    | .call f args =>
      let r ← one lib ⟨e,o,ann,ty,f,args,s⟩
      let below ← descend e n r.inside (child o 0) r.body
      return below ++ [r]
    | .ctor _ xs | .memop _ xs => children xs
    | .not x | .convInt _ x | .isScalar x | .isInteger x | .isSigned x | .isUnsigned x | .bmcAssume x =>
      children [x]
    | .op _ x y | .areCompatible x y | .wrapI _ _ x y | .catchExceptionalCondition _ _ x y
    | .let_ _ x y => children [x,y]
    | .if_ c x y => children [c,x,y]
    | .case_ x cs => children (x :: cs.map Prod.snd)
    | _ => throw .unsupported

/-- The only call-bearing operand of GlobalScalarInit.Syntax.body is the
store RHS. Keep its paths in a separate owner scope. -/
def global (m : Nat) : Scan lib :=
  match p.global.shape.storeAction with
  | .mk _ (.mk _ _ (.store _ _ _ rhs _)) => descend lib (Stage.path .store) m [] [] rhs
  | _ => throw .unsupported

variable {fuel n : Nat} (q : Selected p fuel) (a : EndOf q n)

/-- Both virtual bodies are single Epure nodes. Exactly the run child
has the label on its stack. Esave substitutes defaults without a push. -/
def stackAt (path : Path) : Option Stack :=
  if path = q.body.spine.readerPath ++ [0,1,0,1,0] then enter pinned [] (.run a.ctl.runLabel)
  else some []

/-- Consume the same postorder visits as the action cache. At run/save
only the substituted virtual child is visited. Load type and pointer,
and the first two store operands, must be call-free atoms. -/
def visit (v : Visit) : Scan lib := do
  let some s := stackAt q a v.path | throw .cutoff
  let go := descend lib v.path v.fuel s []
  let .mk _ node := v.body
  match node with
  | .pure x | .if_ x .. | .case_ x _ => go x
  | .action (.mk _ (.mk _ _ (.load (.mk _ _ (.val (.ctype _))) (.mk _ _ (.sym _)) _))) => return []
  | .action (.mk _ (.mk _ _ (.store _ (.mk _ _ (.val (.ctype _))) (.mk _ _ (.sym _)) x _))) => go x
  | .sseq .. | .wseq .. | .bound .. | .nd .. | .unseq .. | .run .. | .save .. => return []
  | _ => throw .unsupported

def positions (rs : List (Entry lib)) := rs.map fun r => (r.call.effect,r.call.occurrence)

def scan : Scan lib := do
  let some vs := visits (Replay.scope q a false) (walkFuel q n) [] q.source | throw .visits
  let rows ← vs.mapM (visit lib q a)
  if (positions lib rows.flatten).Nodup then return rows.flatten else throw .alias

def allowed (rs : List (Entry lib)) (e o : Path) : Bool := decide ((e,o) ∈ positions lib rs)

/-- Permissions for the same source and library, indexed like the existing
taint replay. The effect path alone would conflate nested pure calls. -/
def inputs (rs : List (Entry lib)) :=
  supplies p lib.runtime lib.digest (enter pinned [] (.run a.ctl.runLabel)).isSome (allowed lib rs) lib.fuel

/-- Source-only admission, keeping the two owners separate. This checks
the structural replay at the entry decision and both pure traversals. -/
structure Admission where
  initializer : List (Entry lib)
  reader : List (Entry lib)
  init : global lib (walkFuel q n) = .ok initializer
  calls : scan lib q a = .ok reader
  replay : Replay.Checks q a (Replay.decision q)

def admit : Option (Admission lib q a) := do
  let ⟨h⟩ ← Replay.check q a (Replay.decision q)
  match hi : global lib (walkFuel q n), hc : scan lib q a with
  | .ok i, .ok c => some ⟨i,c,hi,hc,h⟩
  | _, _ => none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Bounded.Calls
