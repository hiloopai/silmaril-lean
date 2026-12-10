module

public import Silmaril.Logic.Lem.Elaboration.Expression.Defs

/-! # File and module declaration rules -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration

structure Scope where
  path : Key
  visible : Namespace
  exports : Namespace := .mk path [] []
  requests : List Key := []
  defined : List String := []
  aliases : List String := []
  inactiveNames : List String := []
  modules : List String := []
  pending : List (String × Signature) := []
  labels : List String := []

namespace Scope

def key (s : Scope) (x : String) : Key := s.path ++ [x]

def publish (s : Scope) (e : Namespace) : Scope :=
  {s with visible := s.visible.overlay e, exports := s.exports.overlay e}

def putModule (s : Scope) (x : String) (e : Namespace) : Scope :=
  {s.publish (.mk [] [] [(x, e)]) with modules := x :: s.modules}

def enter (s : Scope) (x : String) : Scope :=
  {path := s.key x, visible := s.visible, labels := s.labels}

def leave (s : Scope) (x : String) (child : Scope) : Scope :=
  {s.putModule x child.exports with labels := child.labels}

def available (s : Scope) (x : String) : Bool :=
  !(s.defined.contains x || s.aliases.contains x || s.inactiveNames.contains x ||
    (s.pending.lookup x).isSome)

def validAlias (s : Scope) (x : String) : Option String → Bool
  | none => true
  | some y => match y.toList with
    | [] => false
    | c :: cs => c.isAlpha && cs.all (fun a => a.isAlphanum || a == '_') &&
        y != x && s.available y

/-- A specification's optional ASCII spelling refers to the *same* symbol. -/
def specify (s : Scope) (x : String) (ascii : Option String) (sig : Signature) : Scope :=
  let names := (x :: ascii.toList).map fun y => (y, s.key x)
  {s.publish (.mk [] names []) with
    pending := (x, sig) :: s.pending, aliases := ascii.toList ++ s.aliases}

def bind (s : Scope) (x : String) : Scope :=
  {s.publish (.mk [] [(x, s.key x)] []) with
    defined := x :: s.defined
    pending := s.pending.filter (fun e => e.1 != x)}

def useModules (s : Scope) (a : Surface.ModuleAction) (ms : List Namespace) : Scope :=
  let next := match a with
    | .importOnly => s
    | .openOnly | .openImport => {s with visible := ms.foldl Namespace.overlay s.visible}
    | .includeOnly | .includeImport => ms.foldl publish s
  match a with
  | .importOnly | .openImport | .includeImport =>
    {next with requests := ms.map Namespace.identity ++ s.requests}
  | .openOnly | .includeOnly => next

end Scope

/-- Obligations in source order. Each captures exactly the names in scope there. -/
inductive Job where
  | definition (key : Key) (ns : Namespace) (spec : Option Signature) (rhs : Surface.Expr)
  | claim (key : Key) (ns : Namespace) (kind : Surface.ClaimKind) (body : Surface.Expr)

def directiveTargets : Surface.Directive → Surface.Targets
  | .compileMessage ts .. | .renameModule ts .. | .rename ts .. | .asciiRep ts ..
  | .termination ts .. | .patternMatch ts .. => ts
  | .termRep t .. | .typeRep t .. | .sorts t .. => .only [t]
  | .flag .. => .all

def active (target : Surface.Target) : Surface.DeclNode → Bool
  | .value (.plain ts _) | .value (.inline ts _) | .value (.transform ts _)
  | .value (.recursive ts _) | .relations ts .. | .backendModules _ ts _ => selected target ts
  | .claim k ts .. => selected target (claimTargets k ts)
  | .directive d => selected target (directiveTargets d)
  | _ => true

/-- Inactive definitions still shadow earlier imports. A lookup fails unless
this same key has a preceding definition for the selected target. -/
def Scope.reserve (s : Scope) (x : String) : Scope :=
  {s.publish (.mk [] [(x, s.key x)] []) with inactiveNames := x :: s.inactiveNames}

def inactiveBindings : Surface.DeclNode → Option (List String)
  | .value (.plain _ b) | .value (.inline _ b) | .value (.transform _ b) =>
    (bindingRhs b).map fun (x, _) => [x.val]
  | .value (.recursive _ bs) => bs.mapM fun b => (bindingRhs b).map (·.1.val)
  | .relations _ rs _ => if rs.all (fun r =>
      r.witness.isNone && r.check.isNone && r.functions.isEmpty) then
      some (rs.map (·.name.val)) else none
  | .directive .. | .backendModules .. => some []
  | _ => none

/-- All module paths in one action resolve in the same pre-action environment. -/
inductive ModuleGroup (e : Namespace) : List Surface.Path → List Namespace → Prop where
  | nil : ModuleGroup e [] []
  | cons {p m ps ms} : e.ContainsModule (components p) m → ModuleGroup e ps ms →
      ModuleGroup e (p :: ps) (m :: ms)

/-- Atomic changes to the namespace, with at most one expression obligation. -/
inductive Action (target : Surface.Target) (s : Scope) : Surface.DeclNode → Scope → List Job → Prop where
  | inactive {d xs} : active target d = false → inactiveBindings d = some xs →
      (xs.any s.aliases.contains) = false → Action target s d (xs.foldl Scope.reserve s) []
  | inactiveClaim {k ts x e} : selected target (claimTargets k ts) = false → x.val ∉ s.labels →
      Action target s (.claim k ts x e) {s with labels := x.val :: s.labels} []
  | modules {a ps ms} : ModuleGroup s.visible ps ms →
      Action target s (.modules a ps) (s.useModules a ms) []
  | alias {x p m} : x.val ∉ s.modules → s.visible.ContainsModule (components p) m →
      Action target s (.moduleAlias x p) (s.putModule x.val m) []
  | spec {x ascii ty sig} : s.available x.val = true → s.validAlias x.val ascii = true →
      Specifies ty sig → Action target s (.spec x ascii ty) (s.specify x.val ascii sig) []
  | value {ts b x e} : selected target ts = true → bindingRhs b = some (x, e) →
      x.val ∉ s.defined → x.val ∉ s.aliases →
      Action target s (.value (.plain ts b)) (s.bind x.val)
        [.definition (s.key x.val) s.visible (s.pending.lookup x.val) e]
  | claim {k ts x e} : selected target (claimTargets k ts) = true → x.val ∉ s.labels →
      Action target s (.claim k ts x e) {s with labels := x.val :: s.labels}
        [.claim (s.key x.val) s.visible k e]

/-- Lexical occurrence in the original AST. Paths include enclosing module
names and do not follow aliases, opens or includes. -/
inductive Occurs (d : Surface.DeclNode) : Key → List Surface.Decl → Key → Prop where
  | head {path span ds} : Occurs d path (⟨span, d⟩ :: ds) path
  | tail {path x ds k} : Occurs d path ds k → Occurs d path (x :: ds) k
  | nest {path span x body ds k} : Occurs d (path ++ [x.val]) body k →
      Occurs d path (⟨span, .moduleDef x body⟩ :: ds) k

/-- A complete block discharges every pending specification in its own scope.
A nested module publishes only its exports. Labels are unique throughout a file. -/
inductive Layout (target : Surface.Target) : Scope → List Surface.Decl → Scope → List Job → Prop where
  | done {s} : s.pending = [] → Layout target s [] s []
  | step {s d ds mid out xs ys} : Action target s d.val mid xs →
      Layout target mid ds out ys → Layout target s (d :: ds) out (xs ++ ys)
  | nest {s span x body ds inner out xs ys} : x.val ∉ s.modules →
      Layout target (s.enter x.val) body inner xs → Layout target (s.leave x.val inner) ds out ys →
      Layout target s (⟨span, .moduleDef x body⟩ :: ds) out (xs ++ ys)

end Silmaril.Logic.Lem.Elaboration
