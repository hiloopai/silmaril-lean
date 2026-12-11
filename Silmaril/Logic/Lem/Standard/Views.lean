module

public import Silmaril.Logic.Lem.Standard.Dispatch
public import Silmaril.Logic.Lem.Standard.LocalMatch.Defs
public import Silmaril.Logic.Lem.Datatype.Adapter.Coverage.Resolver
public import Silmaril.Logic.Lem.Datatype.Adapter.Expression.Guard
public import Silmaril.Logic.Lem.Datatype.Adapter.Expression.Signature
public import Silmaril.Logic.Lem.Numeric.Adapter.Defs
public import Silmaril.Logic.Lem.Pattern.Number.Methods
public import Silmaril.Logic.Lem.Pattern.StringLiteral.Defs
public import Silmaril.Logic.Lem.Pattern.UnitLiteral.Defs
public import Silmaril.Logic.Lem.Pattern.Vector.Coverage.Thms
public import Silmaril.Logic.Lem.Library.Strings.Pattern.Defs
public import Silmaril.Logic.Lem.Library.Strings.Pattern.Sites
public import Silmaril.Logic.Lem.Sugar.Adapter.Standard
public import Silmaril.Logic.Lem.Library.Collections.Pattern.Defs
public import Silmaril.Logic.Lem.Library.Collections.Pattern.Sites

/-! # The same pattern views in cases, bindings and collection generators -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard

open Core Elaboration

variable {t : Surface.Target} (p : Prepared t)

/-- Require both primitive interpretations in the actual preceding frame. -/
structure Views (f : Frame) where
  data : Datatype.Adapter.Views p.groups f
  vectors : Pattern.Linker.ImportAt f (Numeric.Vector.model p.types)
  strings? : Option (Pattern.Linker.ImportAt f (Library.Scalar.model p.types) ×
    @Pattern.Includes f.types _ _ f.runtime (@Core.Lists.model f.types)) := none
  sets? : Option (Library.Collections.Patterns.Support f p.carriers p.collections) := none
  numbers? : Option (Pattern.Number.Support f) := none

def Views.vectorTable {p : Prepared t} {f : Frame} (v : Views p f) :=
  Pattern.Vector.table (Datatype.Adapter.Coverage.table p.groups v.data.types) v.vectors.types

def Views.nominalTable {p : Prepared t} {f : Frame} (v : Views p f) :=
  Pattern.NominalNat.table v.vectorTable (v.data.types.trans p.scalars.eq_types.symm)

def Views.table {p : Prepared t} {f : Frame} (v : Views p f) :=
  Library.Strings.Patterns.table v.nominalTable (v.data.types.trans p.scalars.eq_types.symm)

@[instance_reducible] def Views.observations {p : Prepared t} {f : Frame} (v : Views p f) :=
  Datatype.Adapter.Coverage.observations v.table

def vectorInfo {f : Frame} (v : Pattern.Linker.ImportAt f (Numeric.Vector.model p.types))
    (obs : @Pattern.Observations f.types) {n : Nat} (a : Ty n) :
    Option (@Pattern.VectorInfo f.types obs _ _ f.runtime a) := by
  obtain ⟨D, symbols⟩ := v
  cases f
  cases D
  letI := obs
  exact Numeric.Vector.info? symbols a

def Views.extend {p : Prepared t} {f : Frame} (v : Views p f) (ns : Namespace) {n : Nat}
    (r : @Pattern.Resolver f.types v.observations _ f.runtime n) :
    @Pattern.Resolver f.types v.observations _ f.runtime n :=
  letI := f.types
  letI := v.observations
  let ordinary := v.data.coveredWith v.table ns r
  let stringHead := fun cons => v.strings?.map fun (scalar, lists) =>
    Library.Strings.Patterns.headAt scalar lists v.nominalTable r cons
  let maybeHead := fun name => (p.groups.constructor? ["Maybe", name]).map fun ⟨g, id⟩ =>
    Datatype.Adapter.Coverage.head (n := n) v.table
      (includeThrough v.data.includes (Datatype.Adapter.inclusion (v.data.types.symm ▸ p.groups.realizes _ g.property))) id
  let qualified := { ordinary with
    number? := (Pattern.Number.extend v.numbers? ns ordinary).number?
    vector? := Pattern.Vector.infoAt v.vectors (Datatype.Adapter.Coverage.table p.groups v.data.types)
      (v.data.types.trans p.scalars.eq_types.symm)
    head? id := match Library.Strings.Patterns.registered? ns id with
      | some ["String", "empty_string"] => stringHead false
      | some ["String", "cons_string"] => stringHead true
      | some ["Transform", "None"] => maybeHead "Nothing"
      | some ["Transform", "Some"] => maybeHead "Just"
      | _ => match Library.Collections.Patterns.registered? ns id with
        | some single => v.sets?.map (fun s => s.head r single)
        | none => ordinary.head? id }
  match v.strings? with
  | some (scalar, _) =>
    let numbers := Pattern.NominalNat.extend scalar v.vectorTable qualified
    let chars := Pattern.Character.extend scalar numbers
    Pattern.UnitLiteral.extend scalar (Pattern.StringLiteral.extend scalar chars)
  | none => qualified

def Prepared.patterns : Pattern.Linker.Profile where
  Evidence := Views p
  observations v := v.observations
  extend v ns _ := v.extend ns

def Prepared.sugar : Sugar.Adapter.Profile where
  records? := some {
    project? ns ls e := (Datatype.Adapter.project ns ls e).map Subtype.val
    field? := p.groups.fieldScheme? }
  views f obs := {v : Views p f // v.observations = obs}
  resolver f ns ps k :=
    let r := Sugar.Adapter.defaultResolver f ns ps k
    match k.views? with
    | none => r
    | some ⟨v, h⟩ => h ▸ v.extend ns (h.symm ▸ r)

def Prepared.viewRules : Rules :=
  (p.groups.rules t).union (Numeric.Adapter.rules t p.types) rfl

def Prepared.views {r : Rules} (i : Component p.viewRules r p.types)
    (w : World) (hr : w.rules = some r) (hd : w.types = p.types) : Views p w.frame :=
  have eq : (p.groups.rules t).target = (Numeric.Adapter.rules t p.types).target := rfl
  let v := (Component.right eq).trans i
  let h := hd.trans p.vectors.symm
  let op := Numeric.Adapter.operations (cast (congrArg (Component (Numeric.Adapter.rules t p.types) r) p.vectors.symm) v) hr h
  ⟨p.groups.views ((Component.left eq).trans i) w hr hd, ⟨h, op.vec⟩, none, none, none⟩

def Prepared.stringViews {r : Rules} (lib : Component (Library.Adapter.rules t p.types) r p.types)
    (i : Component p.viewRules r p.types) (w : World) (hr : w.rules = some r) (hd : w.types = p.types) :
    Views p w.frame :=
  let eq := hd.trans p.scalars.eq_types.symm
  let b := p.scalars.eq_types.symm ▸ lib.primitives
  let ops := includeThrough (w.includes hr eq) (includeThrough b (Library.Adapter.ownBasis t p.types))
  { p.views i w hr hd with strings? := some (⟨eq, Library.Adapter.Imports.scalar ops⟩, w.listsIncludes hr rfl) }

def Prepared.classViews {r : Rules} (cls : Component (Classes.Adapter.rules t) r p.types)
    (lib : Component (Library.Adapter.rules t p.types) r p.types)
    (i : Component p.viewRules r p.types) (w : World) (hr : w.rules = some r) (hd : w.types = p.types) :
    Views p w.frame :=
  { p.stringViews lib i w hr hd with
    numbers? := some (.ofWorld hr cls.notes (Library.Adapter.importsAt p.scalars.eq_types lib hr hd)) }

def Prepared.syntaxRules :=
  (p.viewRules.union (Pattern.Linker.rulesWith p.patterns t p.types) rfl).union
    (Sugar.Adapter.standardRules t p.sets p.sugar) rfl

def Prepared.casePart {r} (i : Component p.syntaxRules r p.types) :
    Component (p.viewRules.union (Pattern.Linker.rulesWith p.patterns t p.types) rfl) r p.types :=
  (Component.left (a := p.viewRules.union (Pattern.Linker.rulesWith p.patterns t p.types) rfl)
    (b := Sugar.Adapter.standardRules t p.sets p.sugar) rfl).trans i

/-- Compose the symbol maps without evaluating the interpretation of the
quantifier. The reduct equation is needed only in the proof. -/
def fullThrough {D : TypeModel} {F G} {M : @Model D F} {N : @Model D G}
    (i : @Pattern.Includes D _ _ M N) (q : @Sugar.Full D _ N) : @Sugar.Full D _ M :=
  ⟨q.hom.comp i.hom, (includeThrough i q).agrees⟩

/-- A written flat tuple fixes an arity that cannot be recovered from
the lowered product alone. Infer domains separately with the existing
record and collection hints, then pack them at the written widths.
No grouping key or replacement body is supplied to the checker. -/
def Prepared.tupleProposal (w : World) (ns : Namespace) (e : Surface.Expr) : Option Scheme := do
  let (ps, body) := Annotation.formals e.val
  let groups := ps.map fun x => match x.val with
    | .tuple xs | .paren ⟨_, .tuple xs⟩ => xs
    | _ => [x]
  guard (groups.any (·.length > 2))
  let s ← Sugar.Adapter.proposeBinding p.sugar w ns (curry groups.flatten ⟨e.span, body⟩)
  return ⟨s.arity, ← Classes.Adapter.regroup (groups.map List.length) s.body⟩

/-- A visible monomorphic callee can fix the types of overloaded
operands several applications deep. Require a unique solution at every
allocated slot. Only the arrow goes back to the source checker. -/
def applicationProposal (w : World) (ns : Namespace) (e : Surface.Expr) : Option Scheme := do
  let (args, body) := Annotation.formals e.val
  guard (!args.isEmpty)
  let (name, n) ← Datatype.Adapter.spine body
  guard (n > 0 && !args.any fun a => (simple a).any (fun (x, _) => x.val == name.root.val))
  let key ← (ns.resolve name.root.span (components name)).toOption
  let ⟨sig, _⟩ ← w.lookup key.val
  guard (sig.arity == 0)
  let expr ← matrixHint w ns [] (4 * e.span.stop.offset + 1) e
  let g := Inference.generate (n := 0) Fin.elim0 0 expr
  let sol ← (Pattern.Linker.Constraints.Shape.mk g.next g.constraints).solveClosed
  let ty ← Pattern.Linker.Constraints.known (g.type.subst sol.subst)
  guard (TupleShape.clear ty)
  return ⟨0, ty⟩

/-- Both consumers see the same nominal observations and vector operators.
The enclosing component supplies their reference inclusions after every import. -/
def Prepared.viewHooks (a : Adapter p.viewRules p.types) {r} (i : Component p.syntaxRules r p.types)
    (views : Component p.viewRules r p.types → (w : World) → w.rules = some r →
      w.types = p.types → Views p w.frame)
    (full : Option (@Sugar.Full p.types _ (r.basis p.types).reference) := none) : Hooks (some r) p.types :=
  let eq₁ : p.viewRules.target = (Pattern.Linker.rulesWith p.patterns t p.types).target := rfl
  let eq₂ : (p.viewRules.union _ eq₁).target = (Sugar.Adapter.standardRules t p.sets p.sugar).target := rfl
  let casesPart := p.casePart i
  let collections := (Component.right eq₂).trans i
  let owner := (Component.left eq₁).trans casesPart
  let inc := (Component.right eq₁).trans casesPart
  let data := (Component.left (a := p.groups.rules t) (b := Numeric.Adapter.rules t p.types) rfl).trans owner
  let patterns := Pattern.Linker.hooksWith inc (views owner)
    (fun w hr hd => some (Datatype.Adapter.Runtime.maker (w := w) (P := p.groups) ⟨t, r, hr, hd, hd.symm ▸ data⟩))
  let guided := { patterns with
    expressionGroup := fun w hr hd ns ps go ls Γ δ e hint group =>
      -- The patterned-lambda checker commits to the whole binder list.
      -- An earlier, unannotated parameter may need a field in the body.
      let inferred := do
        guard hint.isNone
        let .lambda args _ := e.val | none
        guard (args.any fun a => (simple a).isNone)
        let ty ← Sugar.Adapter.fieldArrow w ns ps ls Γ e p.sugar.records?
        return go ls Γ δ e (some ty) group
      inferred <|> patterns.expressionGroup w hr hd ns ps go ls Γ δ e hint group
    propose := fun w hr hd ns e =>
      patterns.propose w hr hd ns e <|> (do
        guard (LocalMatch.candidate (Annotation.formals e.val).2)
        let R := p.patterns.resolver (views owner w hr hd) (Pattern.Linker.imports inc hr hd) ns []
        LocalMatch.propose R ns p.groups e) }
  let sugar := Sugar.Adapter.hooks (p := p.sugar) (target := t) collections.rules fun w hr hd =>
    let v := views owner w hr hd
    let seed := includeThrough (collections.includes hr hd) (Basis.onSelf (Sugar.Adapter.seedModel p.sets))
    let k := Sugar.Adapter.worldKit (views := p.sugar.views) w hr hd p.sets seed
      (full.map (fullThrough (w.includes hr hd)))
    some {k with observations := v.observations, views? := some ⟨v, rfl⟩}
  let proposed := { sugar with
    propose := fun w hr hd ns e => do
      let s ← p.tupleProposal w ns e <|> sugar.propose w hr hd ns e <|> applicationProposal w ns e
      if s.arity == 0 then return s
      let R := p.patterns.resolver (views owner w hr hd) (Pattern.Linker.imports inc hr hd) ns []
      return (LocalMatch.refineLiterals R ns e s).getD s }
  ((a r owner).orElse guided).orElse proposed

def Prepared.withViews (a : Adapter p.viewRules p.types) : Adapter p.syntaxRules p.types :=
  fun _ i => p.viewHooks a i p.views

end Silmaril.Logic.Lem.Standard
