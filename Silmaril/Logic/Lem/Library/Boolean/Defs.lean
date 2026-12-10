module

public import Silmaril.Logic.Lem.Elaboration.Defs
public import Silmaril.Logic.Lem.Pattern.Resolver.Thms

/-! # Checked imports of the six operations of Lem's Bool module -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Boolean
open Core Elaboration

inductive Binary where
  | conj | disj | imp | equiv | xor
  deriving DecidableEq, Repr

inductive Op where
  | neg
  | bin (b : Binary)
  deriving DecidableEq, Repr

def ops : List Op := [.neg, .bin .conj, .bin .disj, .bin .imp, .bin .equiv, .bin .xor]

def Op.names : Op → String × Option String
  | .neg => ("not", none)
  | .bin .conj => ("&&", some "and")
  | .bin .disj => ("||", some "or")
  | .bin .imp => ("-->", some "imp")
  | .bin .equiv => ("<->", some "equiv")
  | .bin .xor => ("xor", none)

def Op.key (o : Op) : Key := ["Bool", o.names.1]

def Op.ty : Op → Ty 0
  | .neg => .arr .bool .bool
  | .bin _ => .arr .bool (.arr .bool .bool)

def Op.result (o : Op) (x y : Bool) : Bool :=
  match o with
  | .neg => !x
  | .bin .conj => x && y
  | .bin .disj => x || y
  | .bin .imp => !x || y
  | .bin .equiv => x == y
  | .bin .xor => x != y

inductive Sym : Scheme → Type where
  | op (o : Op) : Sym ⟨0, o.ty⟩

def fragment : Fragment := ⟨Sym⟩

def model [TypeModel] : Model fragment
  | _, .op .neg, _ => Bool.not
  | _, .op (.bin b), _ => (Op.bin b).result

def entry (o : Op) : Entry fragment := ⟨_, .op o⟩

/-- Canonical identities only. The ASCII spellings live in the published scope. -/
def world : World where
  frag := World.initial.frag.sum fragment
  data := World.initial.data.comp Hom.left
  lists := World.initial.lists.comp Hom.left
  lookup k := (ops.find? (fun o => o.key == k)).map (fun o => (entry o).map Hom.right)
  model := fun [_] => World.initial.model.sum model

def Op.applied (o : Op) (x y : Bool) : ClosedBool world.frag :=
  match o with
  | .neg => .app (.global (F := world.frag) ⟨_, Sum.inr (Sym.op .neg), Fin.elim0⟩) (.bool x)
  | .bin b => .app (.app (.global (F := world.frag) ⟨_, Sum.inr (Sym.op (.bin b)), Fin.elim0⟩) (.bool x)) (.bool y)

-- The Bool equations have no type parameters or nominal types.
attribute [local instance] TypeModel.unit

def patternModel : Model (Data.fragment.sum Pattern.Primitives.fragment) :=
  Data.model.sum Pattern.Primitives.model

def resolver : Pattern.Resolver patternModel 0 where
  data := ⟨Hom.left, rfl⟩
  primitives := ⟨Hom.right, rfl⟩

def literalBody : Pattern.Resolver.Body (Data.fragment.sum Pattern.Primitives.fragment) (.bool : Ty 0)
  | _, ⟨_, .lit (.bool b)⟩ => .ok (.bool b)
  | _, e => reject e.span "expected a Boolean truth table entry"

def Op.input : Op → Ty 0
  | .neg => .bool
  | .bin _ => .prod .bool .bool

def Op.argument (o : Op) (x y : Bool) :
    Pattern.Closed (Data.fragment.sum Pattern.Primitives.fragment) o.input :=
  match o with
  | .neg => .bool x
  | .bin _ => .app (.app ((Data.pair .bool .bool).map Hom.left) (.bool x)) (.bool y)

abbrev Rows := List (Surface.Pattern × Surface.Expr)
abbrev Clauses (o : Op) := List (Pattern.Clause patternModel [] o.input .bool)

/-- The scrutinee must use the distinct, unannotated formals in their original order. -/
def Op.rows? (o : Op) (e : Surface.Expr) : Option Rows := do
  let .lambda ps ⟨_, .cases (some u) rows⟩ := e.val | none
  let xs ← ps.mapM fun p => do
    let (x, none) ← simple p | none
    return x.val
  guard xs.Nodup
  let args ← match o, u.val with
    | .neg, .ident p => some [components p]
    | .bin _, .tuple [⟨_, .ident p⟩, ⟨_, .ident q⟩] => some [components p, components q]
    | _, _ => none
  guard (args = xs.map fun x => [x])
  return rows

def run (o : Op) (cs : Clauses o) (x y : Bool) : Option Bool :=
  (Pattern.compile (l := []) resolver.data (o.argument x y) (.bool false) cs).run
    patternModel Fin.elim0 (fun i => i.elim0)

def applyBody (o : Op) (body : Body world.frag ⟨0, o.ty⟩) (x y : Bool) : Bool :=
  match o, body with
  | .neg, t => t.value world.model Fin.elim0 x
  | .bin _, t => t.value world.model Fin.elim0 x y

/-- A table must hit a real row on every input. The other path uses the ordinary
expression checker (in particular for xor) with only preceding names in scope. -/
inductive Equation (ns : Namespace) (o : Op) (rhs : Surface.Expr) : Prop where
  | table (rows : Rows) (cs : Clauses o) (shape : o.rows? rhs = some rows)
      (resolved : resolver.arms [] o.input .bool literalBody rows = .ok cs)
      (allInputs : ∀ x y, run o cs x y = some (o.result x y))
  | term (t : Checked world ns [] [] Fin.elim0 rhs.val o.ty)
      (allInputs : ∀ x y, applyBody o t.term x y = o.result x y)

def checkEquation (fuel : Nat) (ns : Namespace) (o : Op) (rhs : Surface.Expr) :
    Check (PLift (Equation ns o rhs)) :=
  match shape : o.rows? rhs with
  | some rows =>
    match resolved : resolver.arms [] o.input .bool literalBody rows with
    | .error e => .error e
    | .ok cs =>
      if h : ∀ x y, run o cs x y = some (o.result x y) then
        .ok ⟨.table rows cs shape resolved h⟩
      else reject rhs.span "incomplete or incorrect Bool truth table"
  | none => do
    let t ← checkBody fuel world ns ⟨[], o.ty⟩ rhs
    if h : ∀ x y, applyBody o t.term x y = o.result x y then
      return ⟨.term t h⟩
    else reject rhs.span "incorrect Bool equation"

def binding? (t : Surface.Target) : Surface.DeclNode → Option (Surface.Name × Surface.Expr)
  | .value (.plain ts b) | .value (.inline ts b) =>
    if selected t ts then bindingRhs b else none
  | _ => none

/-- An export needs an actual specification and an actual selected source body. -/
inductive Binds (t : Surface.Target) (ns : Namespace) (o : Op) :
    Surface.DeclNode → Surface.DeclNode → Prop where
  | intro {x alias ty d y rhs} :
      (x.val, alias) = o.names → Specifies ty ⟨[], o.ty⟩ →
      binding? t d = some (y, rhs) → y.val = x.val → Equation ns o rhs →
      Binds t ns o (.spec x alias ty) d

def checkPair (fuel : Nat) (t : Surface.Target) (ns : Namespace) (o : Op)
    (spec defn : Surface.Decl) : Check (PLift (Binds t ns o spec.val defn.val)) :=
  match spec with
  | ⟨_, .spec x alias ty⟩ =>
    if names : (x.val, alias) = o.names then
      if ps : parameters ty.quant = some [] then do
        let ⟨a, ha⟩ ← lowerType [] fuel ty.body
        if eq : a = o.ty then
          match hb : binding? t defn.val with
          | some (y, rhs) =>
            if same : y.val = x.val then do
              let h ← checkEquation fuel ns o rhs
              return ⟨.intro names ⟨ps, .nil, eq ▸ ha⟩ hb same h.down⟩
            else reject y.span "wrong Bool definition name"
          | none => reject defn.span "expected a selected Bool definition"
        else reject ty.body.span "wrong Bool signature"
      else reject ty.body.span "expected a monomorphic Bool signature"
    else reject x.span s!"expected Bool specification {repr o.names}"
  | _ => reject spec.span "expected a Bool specification"

def Op.publish (o : Op) (ns : Namespace) : Namespace :=
  ns.overlay (.mk [] ((o.names.1 :: o.names.2.toList).map fun x => (x, o.key)) [])

/-- Only claims, explicit backend metadata and the inactive implication
override can occur between the specification/definition pairs. -/
def residual (t : Surface.Target) (ns : Namespace) : Surface.DeclNode → Bool
  | .claim .. | .directive (.renameModule ..) | .directive (.termRep ..) => true
  | .value (.inline ts b) =>
    !selected t ts && (bindingRhs b).any (fun p => p.1.val == "imp") &&
      ns.values.lookup "imp" == some ["Bool", "-->"]
  | _ => false

/-- Evidence indexed by the original declarations. Backend declarations cannot
introduce symbols, discharge specifications, or contribute to the equations. -/
inductive Bound (t : Surface.Target) :
    Namespace → List Op → List Surface.Decl → Namespace → Prop where
  | done {ns} : Bound t ns [] [] ns
  | bind {ns o os a b ds out} : Binds t ns o a.val b.val →
      Bound t (o.publish ns) os ds out → Bound t ns (o :: os) (a :: b :: ds) out
  | pass {ns os d ds out} : residual t ns d.val = true →
      Bound t ns os ds out → Bound t ns os (d :: ds) out

structure Import (t : Surface.Target) (ns : Namespace) (os : List Op)
    (ds : List Surface.Decl) where
  exports : Namespace
  bound : Bound t ns os ds exports
  claims : List (Claim world)
  obligations : List Surface.Decl

/-- Narrow profile for the pinned file. All other active declarations fail closed. -/
def checkBlock (fuel : Nat) (t : Surface.Target) (ns : Namespace) (os : List Op) :
    (ds : List Surface.Decl) → Check (Import t ns os ds)
  | [] => match os with
    | [] => .ok ⟨ns, .done, [], []⟩
    | o :: _ => reject default s!"missing Bool specification {repr o.key}"
  | d :: ds =>
    if d.val matches .spec .. then
      match (generalizing := true) os, ds with
      | o :: rest, b :: tail =>
        (checkPair fuel t ns o d b).bind fun h => do
          let r ← checkBlock fuel t (o.publish ns) rest tail
          return ⟨r.exports, .bind h.down r.bound, r.claims, r.obligations⟩
      | _, _ => reject d.span "unexpected or unpaired Bool specification"
    else if pass : residual t ns d.val then do
      let mut claims : List (Claim world) := []
      let mut obligations := []
      match d.val with
      | .claim kind ts x e =>
        if selected t (claimTargets kind ts) then
          match checkBody fuel world ns ⟨[], .bool⟩ e with
          | .error err => throw err
          | .ok body => claims := [⟨["Bool", x.val], kind, e, ns, world, body, .id _⟩]
      | .directive (.renameModule ..) | .directive (.termRep ..) =>
        if active t d.val then obligations := [d]
      | _ => pure PUnit.unit
      let r ← checkBlock fuel t ns os ds
      return ⟨r.exports, .pass pass r.bound, claims ++ r.claims, obligations ++ r.obligations⟩
    else reject d.span "unexpected declaration in Bool"

def empty : Namespace := .mk ["Bool"] [] []

def load (t : Surface.Target) (f : Surface.File) : Check (Import t empty ops f.decls) := do
  unless moduleName f == some "Bool" && (t matches .hol | .isabelle) do
    reject (origin f) "expected Bool on a prover target"
  let labels := f.decls.filterMap fun d =>
    match d.val with | .claim _ _ x _ => some x.val | _ => none
  unless labels.Nodup do reject (origin f) "duplicate Bool claim label"
  checkBlock (4 * f.source.utf8ByteSize + 1) t empty ops f.decls

def Import.registry {t ds} (b : Import t empty ops ds) : Registry :=
  [("Bool", {exports := b.exports, requires := []})]

end Silmaril.Logic.Lem.Library.Boolean
