module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Defs
public import Silmaril.Cerberus.Core.Dynamics.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch

open Core Core.Dynamics

/-- Erase just the pure-expression type slots of the selected reader fragment.
This is not a whole-file erasure. All case arms and operands are traversed. -/
def erasePure : Nat → TypedProfile.Pure → Option PE
  | 0, _ => none
  | fuel+1, .mk a _ e => do
    let p := erasePure fuel
    let erased ← match e with
      | .val v => pure (.val v)
      | .sym s => pure (.sym s)
      | .ctor c ps => pure (.ctor c (← ps.mapM p))
      | .call f ps => pure (.call f (← ps.mapM p))
      | .op op l r => pure (.op op (← p l) (← p r))
      | .not q => pure (.not (← p q))
      | .if_ q l r => pure (.if_ (← p q) (← p l) (← p r))
      | .case_ q bs => pure (.case_ (← p q) (← bs.mapM fun (pat, b) => do
          return (pat, ← p b)))
      | .undef loc ub => pure (.undef loc ub)
      | _ => none
    return .mk a () erased

def eraseAction (fuel : Nat) : PolarizedAction Codec.wireModel Unit BaseType Sym →
    Option (PolarizedAction Codec.wireModel Unit Unit Sym)
  | .mk pol (.mk loc () op) => do
    let p := erasePure fuel
    let erased ← match op with
      | .load t ptr order => pure (.load (← p t) (← p ptr) order)
      | .store locking t ptr v order => pure (.store locking (← p t) (← p ptr) (← p v) order)
      | _ => none
    return .mk pol (.mk loc () erased)

/-- Erase the actual reader spine without replacing `Eunseq` by sequence,
rewriting `Eif`, dropping the unspecified cases, or rewriting diagnostics. -/
def erase : Nat → Body → Option EE
  | 0, _ => none
  | fuel+1, .mk a e => do
    let p := erasePure fuel
    let b := erase fuel
    let erased ← match e with
      | .pure q => pure (.pure (← p q))
      | .action act => pure (.action (← eraseAction fuel act))
      | .wseq pat l r => pure (.wseq pat (← b l) (← b r))
      | .sseq pat l r => pure (.sseq pat (← b l) (← b r))
      | .case_ q bs => pure (.case_ (← p q) (← bs.mapM fun (pat, x) => do
          return (pat, ← b x)))
      | .if_ q l r => pure (.if_ (← p q) (← b l) (← b r))
      | .bound x => pure (.bound (← b x))
      | .unseq xs => pure (.unseq (← xs.mapM b))
      | .nd xs => pure (.nd (← xs.mapM b))
      | .save target args x => pure (.save target (← args.mapM fun (s, metadata, q) => do
          return (s, metadata, ← p q)) (← b x))
      | .run () target args => pure (.run () target (← args.mapM p))
      | _ => none
    return .mk a erased

/-- Inputs for checking the erased reader body. This deliberately carries
no claim that the reader is installed as a standalone procedure. -/
structure ReaderContext where
  projection : TypedProfile.FileProjection
  reader : Reader

instance : Coe Capture ReaderContext := ⟨fun c => ⟨c.projection,c.reader⟩⟩

structure Erased (selected : ReaderContext) where
  body : EE
  erased : erase 128 selected.reader.source = some body
  sites_eq : sites 128 [] body = sites 128 [] selected.reader.source

def Capture.erase (selected : Capture) : Option (Erased selected) :=
  match h : TypedBranch.erase 128 selected.reader.source with
  | none => none
  | some e =>
    if hs : sites 128 [] e = sites 128 [] selected.reader.source then some ⟨e, h, hs⟩ else none

/-- Procedure entry with an existing allocation: use the lexical saved-label
map of the actual erased body, as Core procedure entry does. The caller must
supply and justify the initialized footprint; this does not run startup. -/
def Erased.entry {selected : ReaderContext} (source : Erased selected) (env : Env)
    (m : Mem.Concrete.State) (id addr : Int) : State :=
  ⟨.effectExpr source.body (extendEnv [(selected.projection.global.name,
    .object (.pointer (.allocated id addr)))] env),
    [.procedureReturn (Map.ofList (saves source.body).reverse)], m⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch
