module

public import Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Defs

/-!
# A hidden flexible binder through INSTANCE: the admitted fragment

Row 14 of the semantic coverage ledger asks for the lexical hidden coordinate
through INSTANCE. A home definition `\EE h : F` or `\AA h : F` (*Specifying
Systems* §16.2.4) is replayed by a host through `INSTANCE Home WITH x <- e`.
Instantiation distributes over both quantifiers (§17.8, p. 337): the binder is
explicit, so substitution only has to keep it apart from the substituted `e`,
even when `e` is spelled like the binder.

Three things that the word "rename" can mean are kept apart here:

* **Source spelling.** `Fml.rename` respells a binder and its free uses in the
  home text. `Fml.names` lists every spelling that occurs, for freshness.
* **Declaration identity.** The compiled resolver identifies the binder by its
  declaration site, `.declared (child site (.binder 0))`, whatever its spelling.
  `Fml.lower` takes that choice as the parameter `coord`.
* **Private target coordinate.** In the lowered `DataElab.Temporal.Form`, the
  binder is the coordinate `coord …` that `extendState` adds to the state. Any
  coordinate apart from what the body reads would do (`Fml.Admissible`).

The definitions:

* `Expr`, `Act`, `Fml` and `Spec` are the fragment: names, `TRUE`, `FALSE`,
  prime and `=` in data; `/\` in steps; state predicates, `/\`, `=>`, `[]F`,
  `[][A]_e`, `\EE` and `\AA` in formulas, in a module `VARIABLES v₁, …, vₙ`
  with one nullary definition. `Spec.toSurface` builds the parser's tree.
* `Env` gives each name the host reference it lowers to: a flexible coordinate
  (a variable, or a WITH replacement by a host variable) or a rigid one (a
  replacement by a host constant). `Fml.lower env coord site` mirrors the
  temporal lowering on the fragment, with the sites of the home body: a name
  becomes its reference, a prime keeps its site, and a hidden binder becomes
  `Form.flexQuant` at `coord`, with its spelling bound to that coordinate in
  the body.
* `Fml.denote` is the reference semantics. It does not mention `BindingId`:
  each state gives a value to every spelling, and a hidden binder updates the
  valuation at its spelling on the extended state, through the Core
  `Formula.existsFlex` and `Formula.forallFlex` of stutter-equivalent hiding.

`Thms` proves that admissible lowering denotes the reference formula, and the
consequences for reindexing, renaming and instantiation. That the compiled
passes agree with `Spec.toSurface` and `Fml.lower` is checked on fixtures in
`Examples`. See `docs/projects/logic/tla-alpha-renaming.md#hidden-binder-through-instance`.
-/

@[expose] public section

namespace Silmaril.Logic.Temporal.TLA.AlphaRenaming.Hidden

open Resolution DataElab DataElab.Temporal
open Surface (Ident Quantifier)

universe u

/-! ## The fragment -/

/-- Data expressions: names, `TRUE`, `FALSE`, prime and `=`. -/
inductive Expr where
  | name (spelling : Ident)
  | bool (value : Bool)
  | prime (operand : Expr)
  | eq (left right : Expr)
  deriving DecidableEq, Repr

/-- Step predicates: data, and `/\` between steps. -/
inductive Act where
  | data (expr : Expr)
  | conj (left right : Act)
  deriving DecidableEq, Repr

/-- Temporal formulas. `state p` is a state predicate, `boxAction A e` is `[][A]_e`,
and `hidden kind h F` is `\EE h : F` or `\AA h : F`. -/
inductive Fml where
  | state (p : Act)
  | conj (left right : Fml)
  | implies (left right : Fml)
  | always (p : Fml)
  | boxAction (action : Act) (subscript : Expr)
  | hidden (kind : Quantifier) (binder : Ident) (body : Fml)
  deriving Repr

/-- `---- MODULE name ----`, `VARIABLES variables`, `definition == body`. -/
structure Spec where
  name : Ident
  variables : List Ident
  definition : Ident
  body : Fml
  deriving Repr

/-! ## Embedding into parsed Surface syntax -/

def Expr.toSurface : Expr → Surface.Expr
  | .name spelling => .ref (.operator (.ident spelling)) [] []
  | .bool value => .ref (.operator (.ident (if value then "TRUE" else "FALSE"))) [] []
  | .prime operand => .postfix .prime operand.toSurface
  | .eq left right => .infix (.symbol "=") left.toSurface right.toSurface

def Act.toSurface : Act → Surface.Expr
  | .data expr => expr.toSurface
  | .conj left right => .infix (.symbol "/\\") left.toSurface right.toSurface

def Fml.toSurface : Fml → Surface.Expr
  | .state p => p.toSurface
  | .conj left right => .infix (.symbol "/\\") left.toSurface right.toSurface
  | .implies left right => .infix (.symbol "=>") left.toSurface right.toSurface
  | .always p => .prefix .always p.toSurface
  | .boxAction action subscript => .prefix .always (.action .square action.toSurface subscript.toSurface)
  | .hidden kind binder body => .temporalQuant kind [binder] body.toSurface

def Spec.toSurface (spec : Spec) : Surface.Module where
  name := spec.name
  extendsModules := []
  units := [.variables spec.variables,
    .definition (.operator .ordinary (.ident spec.definition []) spec.body.toSurface)]

/-! ## Source spelling -/

def Expr.names : Expr → List Ident
  | .name spelling => [spelling]
  | .bool _ => []
  | .prime operand => operand.names
  | .eq left right => left.names ++ right.names

def Act.names : Act → List Ident
  | .data expr => expr.names
  | .conj left right => left.names ++ right.names

/-- Every spelling that occurs, bound or free. -/
def Fml.names : Fml → List Ident
  | .state p => p.names
  | .conj left right | .implies left right => left.names ++ right.names
  | .always p => p.names
  | .boxAction action subscript => action.names ++ subscript.names
  | .hidden _ binder body => binder :: body.names

/-- Respell every use of `old` as `new`. -/
def Expr.rename (old new : Ident) : Expr → Expr
  | .name spelling => .name (if spelling = old then new else spelling)
  | .bool value => .bool value
  | .prime operand => .prime (operand.rename old new)
  | .eq left right => .eq (left.rename old new) (right.rename old new)

def Act.rename (old new : Ident) : Act → Act
  | .data expr => .data (expr.rename old new)
  | .conj left right => .conj (left.rename old new) (right.rename old new)

/-- Respell the free uses of `old` as `new`; a binder of `old` stops the respelling. -/
def Fml.rename (old new : Ident) : Fml → Fml
  | .state p => .state (p.rename old new)
  | .conj left right => .conj (left.rename old new) (right.rename old new)
  | .implies left right => .implies (left.rename old new) (right.rename old new)
  | .always p => .always (p.rename old new)
  | .boxAction action subscript => .boxAction (action.rename old new) (subscript.rename old new)
  | .hidden kind binder body =>
    .hidden kind binder (if binder = old then body else body.rename old new)

/-- Respell a top-level hidden binder and its uses: `\EE old : F` to `\EE new : F[new/old]`. -/
def Fml.renameBinder (new : Ident) : Fml → Option Fml
  | .hidden kind old body => some (.hidden kind new (body.rename old new))
  | _ => none

/-! ## Lowering -/

/-- The site of the child node reached by `step`. -/
def child (site : Site) (step : Step) : Site := ⟨site.moduleId, site.path ++ [step]⟩

/-- `f` with `spelling` bound to `value`. -/
def assign {α : Type u} (f : Ident → α) (spelling : Ident) (value : α) : Ident → α :=
  fun other => if other = spelling then value else f other

/-- A host reference: a flexible coordinate or a rigid constant. -/
inductive Ref where
  | flexible (id : BindingId)
  | rigid (id : BindingId)
  deriving DecidableEq, Repr

/-- What each spelling lowers to. -/
abbrev Env := Ident → Ref

def Ref.term {signature : ExternalSignature} : Ref → Term signature
  | .flexible id => .flexible id
  | .rigid id => .rigid id

/-- The value of a reference at one state, with rigid constants from `ρ`. -/
def Ref.read {V : Type u} (ρ : RigidEnv V) (s : State V) : Ref → V
  | .flexible id => s id
  | .rigid id => ρ id

variable {signature : ExternalSignature}

/-- Mirror of the data lowering: a prime keeps the site of its node, and its
operand is at `.operand 0` below it. -/
def Expr.lower (env : Env) (site : Site) : Expr → Term signature
  | .name spelling => (env spelling).term
  | .bool value => .boolean value
  | .prime operand => .prime site (operand.lower env (child site (.operand 0)))
  | .eq left right =>
    .eq false (left.lower env (child site (.operand 0))) (right.lower env (child site (.operand 1)))

theorem Expr.lower_checkScope (env : Env) (e : Expr) (site : Site) (scope : WitnessScope) :
    (e.lower (signature := signature) env site).checkScope scope = true := by
  induction e generalizing site scope with
  | name spelling => cases h : env spelling <;> simp [Expr.lower, h, Ref.term, Term.checkScope]
  | _ => simp_all [Expr.lower, Term.checkScope]

/-- A lowered data leaf, with no witness slots. -/
def Expr.scoped (env : Env) (site : Site) (e : Expr) : ScopedExpr signature :=
  ⟨e.lower env site, [], e.lower_checkScope env site _⟩

def Act.lower (env : Env) (site : Site) : Act → Predicate signature
  | .data expr => .data (expr.scoped env site)
  | .conj left right =>
    .binary .and (left.lower env (child site (.operand 0))) (right.lower env (child site (.operand 1)))

/-- Mirror of the temporal lowering. A hidden binder declared at `site` lowers to
the coordinate `coord (child site (.binder 0))`, and its body is lowered with the
binder's spelling bound to that coordinate. The compiled resolver uses
`coord := .declared`. -/
def Fml.lower (env : Env) (coord : Site → BindingId) (site : Site) : Fml → Form signature
  | .state p => .state (p.lower env site)
  | .conj left right =>
    .binary .and (left.lower env coord (child site (.operand 0)))
      (right.lower env coord (child site (.operand 1)))
  | .implies left right =>
    .binary .implies (left.lower env coord (child site (.operand 0)))
      (right.lower env coord (child site (.operand 1)))
  | .always p => .always (p.lower env coord (child site (.operand 0)))
  | .boxAction action subscript =>
    let bracket := child site (.operand 0)
    .alwaysBracket (action.lower env (child bracket (.operand 0)))
      [subscript.scoped env (child bracket (.operand 1))]
  | .hidden kind binder body =>
    let c := coord (child site (.binder 0))
    .flexQuant kind c (body.lower (assign env binder (.flexible c)) coord (child site .body))

/-- Every hidden coordinate is apart from the flexible coordinate of every other
spelling in scope where it is declared, so no read is captured. -/
def Fml.Admissible (env : Env) (coord : Site → BindingId) (site : Site) : Fml → Prop
  | .state _ | .boxAction _ _ => True
  | .conj left right | .implies left right =>
    left.Admissible env coord (child site (.operand 0)) ∧ right.Admissible env coord (child site (.operand 1))
  | .always p => p.Admissible env coord (child site (.operand 0))
  | .hidden _ binder body =>
    let c := coord (child site (.binder 0))
    (∀ spelling, spelling ≠ binder → env spelling ≠ .flexible c) ∧
      body.Admissible (assign env binder (.flexible c)) coord (child site .body)

/-- The definition body of a `Spec`, which is unit 1 of its module. -/
def Spec.site (moduleId : ModuleId) : Site := ⟨moduleId, [.unit 1, .body]⟩

/-! ## Reference semantics over spellings -/

variable {V : Type u}

/-- Values of data at a source and a target valuation of spellings. -/
noncomputable def Expr.eval (B : Booleans V) (s t : Ident → V) : Expr → V
  | .name spelling => s spelling
  | .bool value => if value then B.trueValue else B.falseValue
  | .prime operand => operand.eval B t t
  | .eq left right => B.ofProp (left.eval B s t = right.eval B s t)

noncomputable def Act.eval (B : Booleans V) (s t : Ident → V) : Act → V
  | .data expr => expr.eval B s t
  | .conj left right => Logic.and.eval B (left.eval B s t) (right.eval B s t)

/-- The reference formula. `val` gives each state's value of every spelling;
a hidden binder extends the state by one coordinate and reads its spelling there. -/
noncomputable def Fml.denote (B : Booleans V) : {S : Type u} → (S → Ident → V) → Fml → Formula S
  | _, val, .state p => .state fun s => B.holds (p.eval B (val s) (val s))
  | _, val, .conj left right => .conj (left.denote B val) (right.denote B val)
  | _, val, .implies left right => (left.denote B val).imp (right.denote B val)
  | _, val, .always p => .always (p.denote B val)
  | _, val, .boxAction action subscript =>
    .alwaysBracket (fun s t => B.holds (action.eval B (val s) (val t)))
      (fun s => [subscript.eval B (val s) (val s)])
  | _, val, .hidden .exists binder body =>
    .existsFlex (body.denote B fun z => assign (val z.1) binder z.2)
  | _, val, .hidden .forall binder body =>
    .forallFlex (body.denote B fun z => assign (val z.1) binder z.2)

/-- The valuation of spellings that `env` induces on the states read by `read`. -/
def Env.valuation {S : Type u} (env : Env) (ρ : RigidEnv V) (read : S → State V) : S → Ident → V :=
  fun s spelling => (env spelling).read ρ (read s)

end Silmaril.Logic.Temporal.TLA.AlphaRenaming.Hidden
