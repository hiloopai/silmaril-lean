module

public import Silmaril.Logic.Temporal.TLA.DataElab.Endpoints.Defs

/-!
# Pass to reference: a structural certificate for compiled action lowering

The compiled lowering (`DataElab.Endpoints.lowerAction`) is private native code,
and the kernel cannot see what it does. This file states a total,
kernel-visible check of one of its outputs against the resolved input that
produced it, and a reference meaning for that input.

* `Input` is the resolved input of one nullary definition: its home site, its
  parsed body, and its module's reference table and binding records.
  `Input.ofRegistry` reads it from the resolver's `CheckedRegistry` exactly
  where the lowering selects the definition.
* `Input.lower` restates the lowering, construct by construct, on an admitted
  fragment (`Shape`, read from the parsed tree by `Shape.ofSurface`): names resolved to `TRUE`, `FALSE`, a variable, a constant or a
  nullary LET binder in the environment; natural-number literals; prime;
  `\lnot`; `=`, `/=` and the pinned Apalache `:=` (read as `=`); `\land`,
  `\lor`, `=>` and `\equiv`; and nullary `LET` with one definition. Each
  operator is read from the resolver's reference at its site, not from its
  spelling. Anything else is `none`.
* `Input.denote` is the reference meaning of the same syntax: a value for each
  pair of current and next flexible assignments. Variables read the current
  assignment, prime moves to the next one, a literal is `ops.numeral`, and the operators use the data
  semantics' own Boolean primitives (`Booleans.ofProp`, `Logic.eval` and the
  negation policy). LET binders take their meaning from an explicit
  environment.
* `Input.certifies input term` holds when `Input.lower` of the input is exactly
  `term`. `CertifiedAction` packages a compiled action with the input it was
  selected from and that check, and `lowerActionCertified` runs the compiled
  lowering and then the check. The compiled result is returned unchanged.

`Thms` proves that a certified output denotes the reference meaning of its
resolved input (`Input.lower_denote`, `CertifiedAction.eval_denote`). The
parser, the resolver, the level check and the compiled lowering are outside the
theorem: the certificate reads their outputs. See
`docs/projects/logic/tla-pass-reference.md`.
-/

@[expose] public section

namespace Silmaril.Logic.Temporal.TLA.PassReference

open Resolution DataElab

universe u

/-! ## The resolved input -/

/-- One nullary definition as the resolver left it. -/
structure Input where
  /-- The declaration site of the definition; its body is at `home.child .body`. -/
  home : Site
  body : Surface.Expr
  references : List (Path × Reference)
  bindings : List Binding
  deriving Repr

/-- The selected definition, read as `DataElab.definitionBody` reads it: a
declared nullary operator whose parsed body is the definition at `[.unit i]`. -/
def Input.ofRegistry (registry : CheckedRegistry) : BindingId → Option Input
  | .builtin _ => none
  | .declared home => do
    let mod ← registry.moduleAt home.moduleId
    let binding ← mod.bindings.find? fun binding => binding.id = .declared home
    unless binding.kind = .operator ∧ binding.slots = [] do none
    let source ← mod.source
    let [.unit index] := home.path | none
    let .definition (.operator _ _ body) ← source.units[index]? | none
    return ⟨home, body, mod.references, mod.bindings⟩

/-- The declaration an application at `path` resolves to. -/
def Input.target (input : Input) (path : Path) : Option BindingId :=
  match input.references.lookup path with
  | some ⟨id, .application⟩ => some id
  | _ => none

/-- The names that lower to a leaf. -/
inductive Leaf where
  | boolean (value : Bool)
  | variable (id : BindingId)
  | constant (id : BindingId)
  deriving DecidableEq, Repr

/-- Classify a resolved declaration outside the LET environment. -/
def Input.leaf (input : Input) : BindingId → Option Leaf
  | .builtin (.ident "TRUE") => some (.boolean true)
  | .builtin (.ident "FALSE") => some (.boolean false)
  | .builtin _ => none
  | id@(.declared _) => do
    let binding ← input.bindings.find? fun binding => binding.id = id
    unless binding.slots = [] do none
    match binding.kind with
    | .variable => some (.variable id)
    | .constant => some (.constant id)
    | _ => none

/-- The pinned Apalache revision whose `:=` the fragment admits. -/
def apalacheRevision : String := "7954daf7563a69cce9d0b89c8542e40bf46f7c6e"

/-- The reserved module identity for the pinned Apalache standard module. Link
it only to source attested against `src/tla/Apalache.tla` at
`apalacheRevision`. -/
def apalacheId : ModuleId := "apalache/" ++ apalacheRevision ++ "/Apalache"

/-- `__x := __e == __x = __e`, the first unit of the pinned `Apalache` module. -/
def apalacheAssign : Site := ⟨apalacheId, [.unit 0]⟩

/-- The operators of the fragment, by declaration identity: built-ins, and the
pinned Apalache `:=`, which the fragment reads as `=`. -/
inductive Op where
  | prime
  | not
  | eq (negated : Bool)
  | logic (op : Logic)
  deriving DecidableEq, Repr

def Op.ofId : BindingId → Option Op
  | .builtin (.symbol .postfix "'") => some .prime
  | .builtin (.symbol .prefix "\\lnot") => some .not
  | .builtin (.symbol .infix "=") => some (.eq false)
  | .builtin (.symbol .infix "/=") => some (.eq true)
  | .builtin (.symbol .infix "\\land") => some (.logic .and)
  | .builtin (.symbol .infix "\\lor") => some (.logic .or)
  | .builtin (.symbol .infix "=>") => some (.logic .implies)
  | .builtin (.symbol .infix "\\equiv") => some (.logic .equiv)
  | .declared site => if site = apalacheAssign then some (.eq false) else none
  | _ => none

/-- The fragment operator applied at `path`. -/
def Input.op (input : Input) (path : Path) : Option Op :=
  (input.target path).bind Op.ofId

/-! ## The admitted shapes -/

/-- The parsed forms of the fragment. Which operator a node applies, and what
a name means, are read from the resolver's reference at the node's site. -/
inductive Shape where
  /-- A reference `name` with no arguments or selectors. -/
  | name
  /-- A natural-number literal. -/
  | numeral (value : Nat)
  | postfix (operand : Shape)
  | prefix (operand : Shape)
  | infix (left right : Shape)
  /-- `LET binder == definition IN body` with one nullary definition. -/
  | letIn (definition body : Shape)
  deriving DecidableEq, Repr

/-- Read the admitted shape of a parsed expression. Anything else is `none`. -/
def Shape.ofSurface : Surface.Expr → Option Shape
  | .ref (.operator _) [] [] => some .name
  | .literal (.natural value) => some (.numeral value)
  | .postfix _ operand => (ofSurface operand).map .postfix
  | .prefix _ operand => (ofSurface operand).map .prefix
  | .infix _ left right => do return .infix (← ofSurface left) (← ofSurface right)
  | .letIn [.definition (.operator _ (.ident _ []) definition)] body => do
    return .letIn (← ofSurface definition) (← ofSurface body)
  | _ => none

/-! ## Lowering, restated on the fragment -/

/-- A leaf lowers to a literal or a variable read. A constant is a rigid read
only when the signature does not admit it as a primitive. -/
def Leaf.lower (signature : ExternalSignature) : Leaf → Option (Term signature)
  | .boolean value => some (.boolean value)
  | .variable id => some (.flexible id)
  | .constant id => if signature id = none then some (.rigid id) else none

/-- Lower `expr` at `site`. `env` gives each LET binder in scope its lowered
definition. Operands sit at `.operand i`, a LET definition at
`.letDecl 0, .body` and the LET body at `.body`. -/
def Input.lower {signature : ExternalSignature} (input : Input) :
    List (BindingId × Term signature) → Site → Shape → Option (Term signature)
  | env, site, .name =>
    match input.target site.path with
    | none => none
    | some id =>
      match env.lookup id with
      | some term => some term
      | none => (input.leaf id).bind (Leaf.lower signature)
  | _, _, .numeral value => some (.numeral value)
  | env, site, .postfix operand =>
    match input.op site.path with
    | some .prime => (input.lower env (site.child (.operand 0)) operand).map (.prime site)
    | _ => none
  | env, site, .prefix operand =>
    match input.op site.path with
    | some .not => (input.lower env (site.child (.operand 0)) operand).map .not
    | _ => none
  | env, site, .infix left right => do
    let left ← input.lower env (site.child (.operand 0)) left
    let right ← input.lower env (site.child (.operand 1)) right
    match input.op site.path with
    | some (.eq negated) => some (.eq negated left right)
    | some (.logic op) => some (.logic op left right)
    | _ => none
  | env, site, .letIn definition body => do
    let home := site.child (.letDecl 0)
    let meaning ← input.lower env (home.child .body) definition
    input.lower ((.declared home, meaning) :: env) (site.child .body) body

/-- The lowering of the selected definition's body. -/
def Input.lowerBody {signature : ExternalSignature} (input : Input) : Option (Term signature) :=
  (Shape.ofSurface input.body).bind (input.lower [] (input.home.child .body))

/-! ## Reference meaning -/

/-- A value for each pair of current and next flexible assignments. -/
abbrev Meaning (V : Type u) := (BindingId → V) → (BindingId → V) → V

/-- The negation policy of the data semantics. -/
noncomputable def Booleans.negate {V : Type u} (B : Booleans V) (value : V) : V :=
  open Classical in
  if B.IsBoolean value then B.ofProp (¬B.holds value) else B.invalid .negation [value]

/-- The reference meaning of a leaf. `rigid` is the constants' assignment. -/
def Leaf.denote {V : Type u} (B : Booleans V) (rigid : BindingId → V) : Leaf → Meaning V
  | .boolean value => fun _ _ => if value then B.trueValue else B.falseValue
  | .variable id => fun current _ => current id
  | .constant id => fun _ _ => rigid id

/-- The reference meaning of `expr` at `site`, with LET binders read from `env`.
A numeral takes the data semantics' value `ops.numeral`. -/
noncomputable def Input.denote {V : Type u} (ops : DataOperations V) (B : Booleans V) (rigid : BindingId → V)
    (input : Input) :
    List (BindingId × Meaning V) → Site → Shape → Option (Meaning V)
  | env, site, .name =>
    match input.target site.path with
    | none => none
    | some id =>
      match env.lookup id with
      | some meaning => some meaning
      | none => (input.leaf id).map (Leaf.denote B rigid)
  | _, _, .numeral value => some fun _ _ => ops.numeral value
  | env, site, .postfix operand =>
    match input.op site.path with
    | some .prime => (input.denote ops B rigid env (site.child (.operand 0)) operand).map
        fun meaning _ next => meaning next next
    | _ => none
  | env, site, .prefix operand =>
    match input.op site.path with
    | some .not => (input.denote ops B rigid env (site.child (.operand 0)) operand).map
        fun meaning current next => Booleans.negate B (meaning current next)
    | _ => none
  | env, site, .infix left right => do
    let left ← input.denote ops B rigid env (site.child (.operand 0)) left
    let right ← input.denote ops B rigid env (site.child (.operand 1)) right
    match input.op site.path with
    | some (.eq negated) => some (fun current next =>
        B.ofProp (if negated then ¬left current next = right current next
          else left current next = right current next))
    | some (.logic op) => some (fun current next => op.eval B (left current next) (right current next))
    | _ => none
  | env, site, .letIn definition body => do
    let home := site.child (.letDecl 0)
    let meaning ← input.denote ops B rigid env (home.child .body) definition
    input.denote ops B rigid ((.declared home, meaning) :: env) (site.child .body) body

/-- A lowered term takes the value of a meaning at every rigid-fixed pair of
current and next assignments and every witness assignment. -/
def Evaluates {V : Type u} {signature : ExternalSignature} (ops : DataOperations V) (B : Booleans V)
    (external : ExternalInterpretation V signature) (rigid : BindingId → V)
    (term : Term signature) (meaning : Meaning V) : Prop :=
  ∀ current next witnesses, term.eval ops B external ⟨rigid, current⟩ witnesses next = meaning current next

/-- Two LET environments bind the same declarations in the same order, and each
lowered definition evaluates to its meaning. -/
inductive Agrees {V : Type u} {signature : ExternalSignature} (ops : DataOperations V)
    (B : Booleans V) (external : ExternalInterpretation V signature) (rigid : BindingId → V) :
    List (BindingId × Term signature) → List (BindingId × Meaning V) → Prop where
  | nil : Agrees ops B external rigid [] []
  | cons {id : BindingId} {term : Term signature} {meaning : Meaning V} {lowered meant}
      (head : Evaluates ops B external rigid term meaning) (tail : Agrees ops B external rigid lowered meant) :
      Agrees ops B external rigid ((id, term) :: lowered) ((id, meaning) :: meant)

/-- The reference meaning of the selected definition's body. -/
noncomputable def Input.denoteBody {V : Type u} (ops : DataOperations V) (B : Booleans V)
    (rigid : BindingId → V) (input : Input) : Option (Meaning V) :=
  (Shape.ofSurface input.body).bind (input.denote ops B rigid [] (input.home.child .body))

/-- The reference meaning of the definition `id` in a resolved registry. -/
noncomputable def denoteDefinition {V : Type u} (ops : DataOperations V) (B : Booleans V)
    (rigid : BindingId → V) (registry : CheckedRegistry) (id : BindingId) : Option (Meaning V) :=
  (Input.ofRegistry registry id).bind (Input.denoteBody ops B rigid)

/-! ## The certificate -/

/-- Structural equality on the fragment's lowered terms. Other forms are unequal. -/
def Term.sameCore {signature : ExternalSignature} : Term signature → Term signature → Bool
  | .rigid a, other => match other with | .rigid b => a == b | _ => false
  | .flexible a, other => match other with | .flexible b => a == b | _ => false
  | .boolean a, other => match other with | .boolean b => a == b | _ => false
  | .numeral a, other => match other with | .numeral b => a == b | _ => false
  | .prime s a, other => match other with
    | .prime t b => s == t && Term.sameCore a b
    | _ => false
  | .not a, other => match other with | .not b => Term.sameCore a b | _ => false
  | .eq n a b, other => match other with
    | .eq m c d => n == m && Term.sameCore a c && Term.sameCore b d
    | _ => false
  | .logic o a b, other => match other with
    | .logic p c d => o == p && Term.sameCore a c && Term.sameCore b d
    | _ => false
  | _, _ => false

/-- `term` is the fragment lowering of the resolved input. -/
def Input.certifies {signature : ExternalSignature} (input : Input) (term : Term signature) : Bool :=
  match input.lowerBody with
  | some lowered => Term.sameCore lowered term
  | none => false

/-- A compiled action bound to the resolved input it was selected from, with
the structural check of its term against that input. -/
structure CertifiedAction (registry : CheckedRegistry) (signature : ExternalSignature)
    (id : BindingId) where
  action : Endpoints.CheckedAction signature
  input : Input
  selected : Input.ofRegistry registry id = some input
  certified : input.certifies action.term = true

/-- Check a compiled action against the definition it was selected from. -/
def certify {signature : ExternalSignature} (registry : CheckedRegistry) (id : BindingId)
    (action : Endpoints.CheckedAction signature) : Option (CertifiedAction registry signature id) :=
  match selected : Input.ofRegistry registry id with
  | none => none
  | some input =>
    if certified : input.certifies action.term = true then some ⟨action, input, selected, certified⟩
    else none

/-- Run the compiled action lowering, then check its output. The compiled
result and its diagnostics are those of `Endpoints.lowerAction`; the
certificate is `none` outside the fragment. -/
def lowerActionCertified (registry : CheckedRegistry) (externalLevels : Levels.ExternalLevels)
    (signature : ExternalSignature) (maxDepth : Nat) (id : BindingId) :
    Except Endpoints.Diagnostic
      (Endpoints.CheckedAction signature × Option (CertifiedAction registry signature id)) := do
  let action ← Endpoints.lowerAction registry externalLevels signature maxDepth id
  return (action, certify registry id action)

end Silmaril.Logic.Temporal.TLA.PassReference
