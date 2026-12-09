module

public import Silmaril.Logic.Temporal.TLA.Smt.Integer.Defs
public import Silmaril.Logic.Temporal.TLA.Surface.Parser.Defs

/-! # Integer obligations from a parsed TLA+ theorem

`obligation source name` parses a module that `EXTENDS` only `Naturals` and `Integers`, and
projects its theorem `name` into nullary definitions:

* each `NEW c \in S` of the theorem's `ASSUME` list becomes the declaration `CONSTANT c`
  and the hypothesis `c \in S`, with `S` as written;
* each plain hypothesis and the goal become definitions with generated names, which contain
  a colon so that source cannot write them;
* each module `ASSUME` before the theorem becomes a hypothesis, in source order.

The projection resolves against `IntegerSource.inputs`, the signatures attested against the
pinned standard modules, so `Int`, `+`, `<`, … resolve to their originating declaration
identities. Each definition is lowered and level-checked by `IntegerSource.lowerState`.
Other theorems and their proofs are dropped. The theorem's own proof is not read: it is the
statement that is certified.

This front end is compiled code and is not evaluated by the kernel (the parser is
`partial`). A client quotes the lowered terms it returns; the kernel then checks every later
stage against exactly those terms.
-/

@[expose] public section

namespace Silmaril.Logic.Temporal.TLA.Smt.Integer.Source

open Resolution DataElab

inductive Error where
  | parse (message : String)
  /-- Only the pinned `Naturals` and `Integers` may be extended. -/
  | imports (name : String)
  | missingTheorem (name : String)
  | unsupportedStatement
  | unsupportedHypothesis (index : Nat)
  | resolution (message : String)
  | lowering (unit : Nat) (message : String)
  deriving Repr

/-- The pinned modules a source may extend. -/
def imports : ImportMap :=
  [("Naturals", IntegerSource.naturalsId), ("Integers", IntegerSource.integersId)]

def hypothesisName (i : Nat) : Surface.Ident := s!"hypothesis:{i}"
def goalName : Surface.Ident := "goal:"

def nameRef (name : Surface.Ident) : Surface.Expr := .ref (.operator (.ident name)) [] []

def define (name : Surface.Ident) (body : Surface.Expr) : Surface.ModuleUnit :=
  .definition (.operator .ordinary (.ident name []) body)

/-- The projected units and the positions of the hypothesis and goal definitions. -/
structure Projection where
  units : Array Surface.ModuleUnit := #[]
  hypotheses : Array Nat := #[]
  goal : Option Nat := none

def Projection.hypothesis (p : Projection) (body : Surface.Expr) : Projection :=
  { p with units := p.units.push (define (hypothesisName p.hypotheses.size) body),
           hypotheses := p.hypotheses.push p.units.size }

/-- Project the theorem's hypotheses and goal into definitions at its position. -/
def Projection.theorem (p : Projection) (hypotheses : List Surface.Hypothesis)
    (goal : Surface.Expr) : Except Error Projection := do
  let mut p := p
  for (hypothesis, index) in hypotheses.zipIdx do
    match hypothesis with
    | .newBoundConstant name domain =>
      p := { p with units := p.units.push (.constants [.ident name 0]) }
      p := p.hypothesis (.infix (.symbol "\\in") (nameRef name) domain)
    | .statement (.expr body) => p := p.hypothesis body
    | _ => throw (.unsupportedHypothesis index)
  return { p with units := p.units.push (define goalName goal), goal := some p.units.size }

def project (source : Surface.Module) (name : Surface.Ident) :
    Except Error (Surface.Module × Projection) :=
  match go source.units {} with
  | .ok p => .ok ({ source with units := p.units.toList }, p)
  | .error e => .error e
where
  go : List Surface.ModuleUnit → Projection → Except Error Projection
    | [], p => if p.goal.isSome then .ok p else .error (.missingTheorem name)
    | unit :: rest, p =>
      if p.goal.isSome then
        match unit with
        | .assumption .. | .theoremDecl _ => go rest p
        | unit => go rest { p with units := p.units.push unit }
      else
        match unit with
        | .assumption _ body => go rest (p.hypothesis body)
        | .theoremDecl ⟨some n, statement, _⟩ =>
          if n = name then
            match statement with
            | .assumeProve .plain hypotheses .plain goal => do
              go rest (← p.theorem hypotheses goal)
            | .expr goal => do go rest (← p.theorem [] goal)
            | _ => .error .unsupportedStatement
          else go rest p
        | .theoremDecl _ => go rest p
        | unit => go rest { p with units := p.units.push unit }

/-- Parse, project, resolve and lower the theorem `name` of a module. -/
def obligation (text : String) (name : Surface.Ident) (maxDepth : Nat := 64) :
    Except Error Obligation := do
  let source ← (Surface.Parser.parseModule text).mapError (.parse ∘ reprStr)
  for extended in source.extendsModules do
    unless (imports.lookup extended).isSome do throw (.imports extended)
  let (projected, p) ← project source name
  let root : ModuleId := source.name
  let registry ← (resolveWith .core ((root, .parsed projected imports) :: IntegerSource.inputs)
    root).mapError (.resolution ∘ reprStr)
  let lower (unit : Nat) : Except Error Term := do
    let id : BindingId := .declared ⟨root, [.unit unit]⟩
    let checked ← (IntegerSource.lowerState registry maxDepth id).mapError
      (.lowering unit ∘ reprStr)
    return checked.term
  let some goal := p.goal | throw (.missingTheorem name)
  return ⟨← p.hypotheses.toList.mapM lower, ← lower goal⟩

end Silmaril.Logic.Temporal.TLA.Smt.Integer.Source
