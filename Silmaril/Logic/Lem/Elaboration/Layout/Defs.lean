module

public import Silmaril.Logic.Lem.Elaboration.Shape.Annotation
public import Silmaril.Logic.Lem.Elaboration.Code.Annotations
public import Silmaril.Logic.Lem.Elaboration.Unavailable.Defs
public import Silmaril.Logic.Lem.Indreln.Source.Names
public import Silmaril.Logic.Lem.Pattern.Linker.Scope.Names

/-! # File and module declaration rules -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration

/-- Obligations in source order. Each captures exactly the names in scope there. -/
inductive Job where
  | install (scope : Scope) (decl : Surface.Decl) (publication : Publication)
  | definition (key : Key) (ns : Namespace) (spec : Option Signature) (rhs : Surface.Expr)
  | claim (key : Key) (ns : Namespace) (kind : Surface.ClaimKind) (body : Surface.Expr)

/-- A type-only entry originates at a checked `val`. Re-exports and
directives that merely add spellings cannot witness this relation. -/
inductive Unavailable.Issued (jobs : List Job) : Key → Signature → Prop where
  | plain {s span n ascii ty sig await} : SpecifiesIn s.visible ty sig →
      Job.install s ⟨span, .spec n ascii ty⟩ (Unavailable.specPub n.val ascii sig await) ∈ jobs →
      Issued jobs (s.key n.val) sig
  | qualified {s span n ty sig} : Classes.Source.predicates ty ≠ [] →
      SpecifiesIn s.visible (Classes.Source.withoutClasses ty) sig →
      Job.install s ⟨span, .spec n none ty⟩ (Unavailable.qualifiedPub n.val sig) ∈ jobs →
      Issued jobs (s.key n.val) sig

def directiveTargets : Surface.Directive → Surface.Targets
  | .compileMessage ts .. | .renameModule ts .. | .rename ts .. | .asciiRep ts ..
  | .termination ts .. | .patternMatch ts .. => ts
  | .termRep t .. | .typeRep t .. | .sorts t .. => .only [t]
  | .flag .. => .all

/-- Include declarations with lexical effects even where there is no
backend slot. An unrestricted ASCII spelling is a source alias. -/
def active (target : Surface.Target) : Surface.DeclNode → Bool
  | .value v => Directives.valueSelected target v
  | .relations ts .. | .backendModules _ ts _ => selected target ts
  | .claim k ts .. => selected target (claimTargets k ts)
  | .directive (.asciiRep .all ..) => true
  | .directive (.rename ts ..) | .directive (.renameModule ts ..) => Directives.raw target ts
  | .directive d => selected target (directiveTargets d)
  | _ => true

/-- Inactive definitions still shadow earlier imports. A lookup fails unless
this same key has a preceding definition for the selected target. -/
def Scope.reserve (s : Scope) (x : String) : Scope :=
  {s.publish (.mk [] [(x, s.key x)] []) with inactiveNames := x :: s.inactiveNames}

/-- Scope-free inventory. A plain pattern head needs the incoming scope
before its binders can be determined (see `reservations`). -/
def inactiveBindings : Surface.DeclNode → Option (List String)
  | .value (.plain _ b) | .value (.inline _ b) =>
    (bindingRhs b).map fun (x, _) => [x.val]
  | .value (.recursive _ bs) => bs.mapM fun b => (bindingRhs b).map (·.1.val)
  | .relations _ rs rules => some (Indreln.Source.valueNames rs rules)
  | .directive .. | .backendModules .. => some []
  | _ => none

/-- An inactive plain definition can use the ASCII spelling of a local
promise or type-only signature. Both tables must still name that key. -/
def Scope.specAlias (s : Scope) (y : String) : Bool :=
  s.aliases.contains y && (s.visible.values.lookup y).any fun k =>
    let x := k.getLast?.getD ""
    k == s.key x && s.exports.values.lookup y == some k &&
      (s.promised x || (s.visible.unavailableAt k).isSome)

/-- Interpret the written head as a pattern. In a function-shaped let
this branch is taken only for a visible constructor. -/
def headPattern (b : Surface.Binding Surface.Expr) : Surface.Pattern :=
  (Pattern.Expression.localBindingWith (fun _ => true) b).1

/-- Constructor arities come from the preceding scope. If a potential
binder names a tagged constructor with no variant declaration, decline
instead of guessing its arity. -/
def patternReservations (ns : Namespace) (pat : Surface.Pattern) : Option (List String) :=
  let xs := NameRestriction.rowNames ns [] pat
  if xs.any (fun x => (ns.constructorAt [x]).any (fun k => (NameRestriction.variantArity? ns k).isNone))
  then none else some xs

def plainReservations (s : Scope) (b : Surface.Binding Surface.Expr) : Option (List String) :=
  match bindingRhs b with
  | some (x, _) =>
    if s.specAlias x.val then some []
    else if (s.visible.constructorAt [x.val]).isNone then some [x.val]
    else patternReservations s.visible (headPattern b)
  | none => patternReservations s.visible (headPattern b)

/-- Nominal identities and constructor tags affect later lookup even
when no predicate or witness implementation is selected. -/
def Scope.witnessTypes (s : Scope) (rs : List Surface.Relation) : List Core.TypeCtor :=
  (Indreln.Source.witnessNames rs).map fun x => ⟨s.path, x, 0, 0⟩

def Scope.reserveWitnesses (s : Scope) : Surface.DeclNode → Scope
  | .relations _ rs rules =>
    let symbols : Symbols :=
      {types := (s.witnessTypes rs).map fun c => (c.name, c)
       constructors := (Indreln.Source.constructorNames rs rules).map s.key}
    {s.publish (.table [] [] [] symbols) with typeNames := Indreln.Source.witnessNames rs ++ s.typeNames}
  | _ => s

/-- Advance once for the entire original declaration. No signature,
body, implementation or obligation is introduced. -/
def Scope.skip (s : Scope) (d : Surface.DeclNode) (xs : List String) : Scope :=
  let v := xs.foldl Scope.reserve s
  let u := v.reserveWitnesses d
  s.advance {v with visible := u.visible, exports := u.exports, typeNames := u.typeNames}

/-- Inactive inlines such as Bool.imp and other-target definitions
at a local signature's ASCII spelling leave the identity intact. -/
def reservations (s : Scope) (d : Surface.DeclNode) : Option (List String) :=
  match d with
  | .value (.inline ..) => (inactiveBindings d).map fun xs => xs.filter (!s.aliases.contains ·)
  | .value (.plain _ b) => plainReservations s b
  | .relations _ rs _ =>
    if ({types := s.witnessTypes rs} : Publication).valid s then inactiveBindings d else none
  | _ => inactiveBindings d

/-- All module paths in one action resolve in the same pre-action environment. -/
inductive ModuleGroup (e : Namespace) : List Surface.Path → List Namespace → Prop where
  | nil : ModuleGroup e [] []
  | cons {p m ps ms} : e.ContainsModule (components p) m → ModuleGroup e ps ms →
      ModuleGroup e (p :: ps) (m :: ms)

/-- Module boundaries, visibility and all claims belong to the common linker. -/
def adaptable : Surface.DeclNode → Bool
  | .modules .. | .moduleAlias .. | .moduleDef .. | .claim .. => false
  | _ => true

/-- Declaration families that have no built-in rule on the active target. -/
def requiresAdapter : Surface.DeclNode → Bool
  | .types .. | .classDef .. | .instanceDef .. | .relations .. | .directive ..
  | .backendModules .. | .value (.inline ..) | .value (.transform ..) | .value (.recursive ..) => true
  | _ => false

/-- Adapters may lower a signature, but a pending specification on a
source val must retain its primary and ASCII spellings. -/
def Publication.matchesSpec (p : Publication) : Surface.DeclNode → Bool
  | .spec n ascii _ =>
    p.forwardSpec.all (fun (x, y) => x == n.val && y == ascii) &&
    p.pending.all (fun (x, y, _) => x == n.val && y == ascii) &&
    p.pendingFamily.all (fun (x, y, _) => x == n.val && y == ascii)
  | _ => p.forwardSpec.isNone

/-- Parentheses and blocks preserve a whole-definition ascription.
A curried function result or an annotation inside its body does not
specify the type of the enclosing definition. -/
def Shape.ascription : Surface.ExprNode → Option Surface.Ty
  | .typed _ t => some t
  | .paren ⟨_, e⟩ | .block ⟨_, e⟩ => ascription e
  | _ => none

/-- Evidence in the namespace *before* the definition. A consumer
also checks the complete scheme against the installed symbol. -/
def Shape.Ascribed (ns : Namespace) (e : Surface.ExprNode) (b : Shape.Binding) : Prop :=
  ∃ t a, Shape.ascription e = some t ∧
    ∃ k : TupleShape.Key a, Shape.TypeOf ns (annotationParams e) t.val k.val ∧
      b = ⟨⟨(annotationParams e).length, a⟩, k⟩

/-- Atomic changes to the namespace, with at most one expression obligation. -/
inductive Action (target : Surface.Target) (s : Scope) : Surface.DeclNode → Scope → List Job → Prop where
  | install {d span p} : s.adapted = true → active target d = true → adaptable d = true →
      p.valid s = true → p.matchesSpec d = true →
      (Unavailable.required p d → Unavailable.Effect target s d p) →
      (s.remaining.head?.map (·.span)).getD span = span →
      Action target s d (s.install p d) [.install s ⟨span, d⟩ p]
  | scopedSpec {x ascii ty sig} : s.adapted = true → s.available x.val = true →
      s.validAlias x.val ascii = true → SpecifiesIn s.visible ty sig →
      (shape : Option {z : Shape.Scheme sig.scheme // Shape.TypeOf s.visible sig.params ty.body.val z.val}) →
      Action target s (.spec x ascii ty)
        (s.specify x.val ascii sig (some ty.body) (shape.map fun z => ⟨sig.scheme, z.val⟩)) []
  | inactive {d xs} : active target d = false → reservations s d = some xs →
      (xs.any s.aliases.contains) = false → Action target s d (s.skip d xs) []
  | inactiveClaim {k ts x e} : selected target (claimTargets k ts) = false → x.val ∉ s.labels →
      Action target s (.claim k ts x e) (s.advance {s with labels := x.val :: s.labels}) []
  | modules {a ps ms} : ModuleGroup s.visible ps ms →
      Action target s (.modules a ps) (s.useModules a ms) []
  | alias {x p m} : x.val ∉ s.modules → s.visible.ContainsModule (components p) m →
      Action target s (.moduleAlias x p) (s.putModule x.val m) []
  | spec {x ascii ty sig} : s.available x.val = true → s.validAlias x.val ascii = true →
      Specifies ty sig →
      (shape : Option {z : Shape.Scheme sig.scheme // Shape.TypeOf (.mk [] [] []) sig.params ty.body.val z.val}) →
      Action target s (.spec x ascii ty)
        (s.specify x.val ascii sig (some ty.body) (shape.map fun z => ⟨sig.scheme, z.val⟩)) []
  | value {ts b x e} : selected target ts = true → bindingRhs b = some (x, e) →
      x.val ∉ s.defined → x.val ∉ s.aliases →
      (shape : Option {k // s.pending.lookup x.val = none ∧ Shape.Ascribed s.visible e.val k}) →
      Action target s (.value (.plain ts b))
        (s.bindKey x.val (shape.map Subtype.val <|> s.promisedKey x.val))
        [.definition (s.key x.val) s.visible (s.pending.lookup x.val) e]
  | claim {k ts x e} : selected target (claimTargets k ts) = true → x.val ∉ s.labels →
      Action target s (.claim k ts x e) (s.advance {s with labels := x.val :: s.labels})
        [.claim (s.key x.val) s.visible k e]

/-- Lexical occurrence in the original AST. Paths include enclosing module
names and do not follow aliases, opens or includes. -/
inductive Occurs (d : Surface.DeclNode) : Key → List Surface.Decl → Key → Prop where
  | head {path span ds} : Occurs d path (⟨span, d⟩ :: ds) path
  | tail {path x ds k} : Occurs d path ds k → Occurs d path (x :: ds) k
  | nest {path span x body ds k} : Occurs d (path ++ [x.val]) body k →
      Occurs d path (⟨span, .moduleDef x body⟩ :: ds) k

/-- An entire original declaration block. Only syntactic module definitions
introduce child blocks. Imports and aliases do not change this path. -/
inductive BlockIn (root : Key) (decls : List Surface.Decl) : Key → List Surface.Decl → Prop where
  | root : BlockIn root decls root decls
  | child {path ds span x body} : BlockIn root decls path ds →
      ⟨span, .moduleDef x body⟩ ∈ ds → BlockIn root decls (path ++ [x.val]) body

/-- A complete block discharges every pending specification in its own scope.
A nested module publishes only its exports. Labels are unique throughout a file. -/
inductive Layout (target : Surface.Target) : Scope → List Surface.Decl → Scope → List Job → Prop where
  | done {s} : s.pending = [] → s.pendingFamilies = [] → s.pendingUndefined = [] → Layout target s [] s []
  | step {s d ds mid out xs ys} : Action target s d.val mid xs →
      Layout target mid ds out ys → Layout target s (d :: ds) out (xs ++ ys)
  | nest {s span x body ds inner out xs ys} : x.val ∉ s.modules →
      Layout target (s.enter x.val body) body inner xs → Layout target (s.leave x.val inner) ds out ys →
      Layout target s (⟨span, .moduleDef x body⟩ :: ds) out (xs ++ ys)

end Silmaril.Logic.Lem.Elaboration
