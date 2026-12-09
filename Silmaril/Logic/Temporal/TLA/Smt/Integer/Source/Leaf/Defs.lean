module

public import Silmaril.Logic.Temporal.TLA.Smt.Integer.Leaf.Defs
public import Silmaril.Logic.Temporal.TLA.Smt.Integer.Source.Defs

/-! # The `BY ONLY` leaf of a parsed integer TLA+ theorem

`leaf source name` reads the theorem `name` of a module that `EXTENDS` only `Naturals` and
`Integers`, and returns its context, goal and the citations of its proof as a
`Leaf.ByOnly`. It reads exactly one proof shape: a single `BY ONLY f₁, …, fₙ` leaf without
`DEF`. Every other proof is reported as `Unresolved`, never treated as evidence:

* a missing proof, `OMITTED`, `OBVIOUS`, a plain `BY` (which would also use facts made
  usable by `USE`), and a structured proof with steps;
* a `DEF` clause, and an operator definition, `INSTANCE` or `USE`/`HIDE` before the theorem:
  lowering expands operator definitions, so a definition in scope would be unfolded whether
  or not the leaf names it;
* a citation of a theorem, which this seam does not prove, and a citation that is neither a
  name nor `T!label`.

The projection is that of `Source.obligation`, with each fact tagged by how a leaf may use
it (`LeafScope.Origin`): the domain formula of `NEW c \in S`, a hypothesis with its label, or a
preceding module assumption with its name. A hypothesis label is a whole-hypothesis,
parameterless label `lab :: e` of a named theorem, cited as `T!lab`, as in `ProofFrontEnd`.
Labels of one theorem must be distinct.

Which facts are usable is not decided here: the kernel computes it from the returned leaf
(`Leaf.ByOnly.usable`, `Leaf.ByOnly.check`). Like `Source.obligation`, this is compiled code
whose output a client quotes.
-/

@[expose] public section

namespace Silmaril.Logic.Temporal.TLA.Smt.Integer.Source.Leaf

open Resolution DataElab
open LeafScope (Origin Citation)
open Smt.Integer.Leaf (Fact ByOnly Statement)

/-- A proof this seam does not read as a `BY ONLY` leaf. -/
inductive Unresolved where
  | missing
  | omitted
  | obvious
  /-- `BY` without `ONLY`. -/
  | notOnly
  | steps
  /-- `DEF` in the leaf. -/
  | definitions
  /-- An operator definition, `INSTANCE` or directive before the theorem, at a source unit. -/
  | inScope (unit : Nat)
  /-- A citation of a theorem: it is not proved by this seam. -/
  | theoremCitation (name : String)
  | unsupportedCitation
  deriving DecidableEq, Repr

inductive Error where
  | source (error : Source.Error)
  | unresolved (status : Unresolved)
  | duplicateLabel (label : String)
  | labelParameters (label : String)
  deriving Repr

/-- The projected units, each fact with its origin and unit, and the goal's unit. -/
structure Projection where
  units : Array Surface.ModuleUnit := #[]
  facts : Array (Origin × Nat) := #[]
  goal : Option Nat := none
  /-- Named theorems seen so far, for refusing their citation. -/
  theorems : List String := []
  proof : Option Surface.Proof := none

def Projection.fact (p : Projection) (origin : Origin) (body : Surface.Expr) : Projection :=
  { p with units := p.units.push (Source.define (Source.hypothesisName p.facts.size) body),
           facts := p.facts.push (origin, p.units.size) }

def Projection.theorem (p : Projection) (hypotheses : List Surface.Hypothesis)
    (goal : Surface.Expr) : Except Error Projection := do
  let mut p := p
  let mut labels : List String := []
  for (hypothesis, index) in hypotheses.zipIdx do
    match hypothesis with
    | .newBoundConstant name domain =>
      p := { p with units := p.units.push (.constants [.ident name 0]) }
      p := p.fact .domain (.infix (.symbol "\\in") (Source.nameRef name) domain)
    | .statement (.expr (.labeled ⟨label, []⟩ body)) =>
      if labels.contains label then throw (.duplicateLabel label)
      labels := label :: labels
      p := p.fact (.hypothesis (some label)) body
    | .statement (.expr (.labeled ⟨label, _⟩ _)) => throw (.labelParameters label)
    | .statement (.expr body) => p := p.fact (.hypothesis none) body
    | _ => throw (.source (.unsupportedHypothesis index))
  return { p with units := p.units.push (Source.define Source.goalName goal),
                  goal := some p.units.size }

def project (source : Surface.Module) (name : Surface.Ident) : Except Error Projection :=
  go source.units.zipIdx {}
where
  go : List (Surface.ModuleUnit × Nat) → Projection → Except Error Projection
    | [], p => if p.goal.isSome then .ok p else .error (.source (.missingTheorem name))
    | (unit, index) :: rest, p =>
      if p.goal.isSome then
        match unit with
        | .assumption .. | .theoremDecl _ => go rest p
        | unit => go rest { p with units := p.units.push unit }
      else
        match unit with
        | .assumption assumed body => go rest (p.fact (.assumption assumed) body)
        | .theoremDecl ⟨some n, statement, proof⟩ =>
          if n = name then
            match statement with
            | .assumeProve .plain hypotheses .plain goal => do
              go rest { ← p.theorem hypotheses goal with proof }
            | .expr goal => do go rest { ← p.theorem [] goal with proof }
            | _ => .error (.source .unsupportedStatement)
          else go rest { p with theorems := n :: p.theorems }
        | .theoremDecl _ => go rest p
        | .definition _ | .instantiation .. | .directive _ | .recursive _ | .submodule _ =>
          .error (.unresolved (.inScope index))
        | unit => go rest { p with units := p.units.push unit }

/-- The citations of a single `BY ONLY` leaf without `DEF`. -/
def citations (theorems : List String) : Option Surface.Proof → Except Error (List Citation)
  | none => .error (.unresolved .missing)
  | some .omitted => .error (.unresolved .omitted)
  | some .obvious => .error (.unresolved .obvious)
  | some (.steps ..) => .error (.unresolved .steps)
  | some (.byFacts false _) => .error (.unresolved .notOnly)
  | some (.byFacts true cited) => do
    unless cited.defs.isEmpty do throw (.unresolved .definitions)
    -- Names are read and classified by the shared `LeafScope` rules, as in `ProofFrontEnd`.
    cited.facts.mapM fun citation => do
      let some name := LeafScope.Name.ofCitation citation
        | throw (.unresolved .unsupportedCitation)
      match Citation.ofName theorems name with
      | .ok citation => pure citation
      | .error (.theoremCitation fact) => throw (.unresolved (.theoremCitation fact))
      | .error .unsupported => throw (.unresolved .unsupportedCitation)

/-- Parse, project, resolve and lower the theorem `name` and read its `BY ONLY` leaf. -/
def leaf (text : String) (name : Surface.Ident) (maxDepth : Nat := 64) :
    Except Error ByOnly := do
  let source ← (Surface.Parser.parseModule text).mapError (.source ∘ .parse ∘ reprStr)
  for extended in source.extendsModules do
    unless (Source.imports.lookup extended).isSome do throw (.source (.imports extended))
  let p ← project source name
  let cited ← citations p.theorems p.proof
  let root : ModuleId := source.name
  let projected := { source with units := p.units.toList }
  let registry ← (resolveWith .core ((root, .parsed projected Source.imports) ::
    IntegerSource.inputs) root).mapError (.source ∘ .resolution ∘ reprStr)
  let lower (unit : Nat) : Except Error Smt.Integer.Term := do
    let id : BindingId := .declared ⟨root, [.unit unit]⟩
    let checked ← (IntegerSource.lowerState registry maxDepth id).mapError
      (.source ∘ .lowering unit ∘ reprStr)
    return checked.term
  let some goal := p.goal | throw (.source (.missingTheorem name))
  let facts ← p.facts.toList.mapM fun (origin, unit) => do
    return ({ origin, term := ← lower unit } : Fact)
  return ⟨⟨name, facts, ← lower goal⟩, cited⟩

end Silmaril.Logic.Temporal.TLA.Smt.Integer.Source.Leaf
