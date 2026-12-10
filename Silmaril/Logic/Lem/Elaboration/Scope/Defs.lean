module

public import Silmaril.Logic.Lem.Surface.Syntax.Defs
public import Silmaril.Logic.Lem.Core.Defs

/-! # Visible and exported Lem names -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration

/-- Components are separate even if an escaped identifier contains a dot. -/
abbrev Key := List String

def components (p : Surface.Path) : Key := p.root.val :: p.rest.map (·.val)

/-- Constructor tags follow canonical keys even when visible spellings change.
The source declarations allow specialized adapters to recover their metadata. -/
structure Symbols where
  types : List (String × Core.TypeCtor) := []
  constructors : List Key := []
  sources : List (Key × Surface.DeclNode) := []

inductive Namespace where
  | table (identity : Key) (values : List (String × Key))
      (modules : List (String × Namespace)) (symbols : Symbols)

namespace Namespace

def mk (identity : Key) (values : List (String × Key)) (modules : List (String × Namespace)) :=
  table identity values modules {}

def identity : Namespace → Key
  | .table path _ _ _ => path

def values : Namespace → List (String × Key)
  | .table _ vs _ _ => vs

def modules : Namespace → List (String × Namespace)
  | .table _ _ ms _ => ms

def symbols : Namespace → Symbols
  | .table _ _ _ info => info

/-- Leftmost lookup. Lem's environment union gives precedence to the second operand. -/
def overlay (before incoming : Namespace) : Namespace :=
  .table before.identity (incoming.values ++ before.values) (incoming.modules ++ before.modules)
    ⟨incoming.symbols.types ++ before.symbols.types,
     incoming.symbols.constructors ++ before.symbols.constructors,
     incoming.symbols.sources ++ before.symbols.sources⟩

/-- Module paths consult only the module namespace. -/
inductive ContainsModule : Namespace → Key → Namespace → Prop where
  | here (e) : ContainsModule e [] e
  | child {e m result x xs} : e.modules.lookup x = some m →
      ContainsModule m xs result → ContainsModule e (x :: xs) result

/-- A value prefix commits resolution to a field projection. The fragment has no fields. -/
inductive Resolves : Namespace → Key → Key → Prop where
  | value {e x k} : e.values.lookup x = some k → Resolves e [x] k
  | child {e m x xs k} : e.values.lookup x = none → e.modules.lookup x = some m →
      Resolves m xs k → Resolves e (x :: xs) k

def moduleAt (e : Namespace) : (xs : Key) → Option {m // ContainsModule e xs m}
  | [] => some ⟨e, .here e⟩
  | x :: xs =>
    match h : e.modules.lookup x with
    | none => none
    | some m => do
      let ⟨v, hv⟩ ← moduleAt m xs
      return ⟨v, .child h hv⟩

def resolve (e : Namespace) (span : Surface.Span) :
    (xs : Key) → Except Surface.Diagnostic {k // Resolves e xs k}
  | [] => .error ⟨span, "empty value path"⟩
  | [x] =>
    match h : e.values.lookup x with
    | none => .error ⟨span, s!"unbound value {repr x}"⟩
    | some k => .ok ⟨k, .value h⟩
  | x :: y :: xs =>
    match hv : e.values.lookup x with
    | some _ => .error ⟨span, s!"unsupported field projection on {repr x}"⟩
    | none =>
      match hm : e.modules.lookup x with
      | none => .error ⟨span, s!"unbound module {repr x}"⟩
      | some m => do
        let ⟨v, h⟩ ← resolve m span (y :: xs)
        return ⟨v, .child hv hm h⟩

/-- Types have a separate namespace. Value prefixes cannot hide them. -/
def typeAt (ns : Namespace) : Key → Option Core.TypeCtor
  | [] => none
  | [x] => ns.symbols.types.lookup x
  | x :: y :: xs => (ns.modules.lookup x).bind fun m => m.typeAt (y :: xs)

/-- Constructor lookup follows the same shadowing rules as expression lookup. -/
def constructorAt (ns : Namespace) : Key → Option Key
  | [] => none
  | [x] => do
    let k ← ns.values.lookup x
    guard (ns.symbols.constructors.contains k)
    return k
  | x :: y :: xs => do
    guard (ns.values.lookup x).isNone
    let m ← ns.modules.lookup x
    m.constructorAt (y :: xs)

end Namespace

/-- The implicit target set excludes the explicit Lem translation target.
Only OCaml is executable in the pinned source. -/
def selected (target : Surface.Target) : Surface.Targets → Bool
  | .all => target != .lem
  | .only ts => ts.contains target
  | .except ts => target != .lem && !ts.contains target
  | .nonExec => target != .lem && target != .ocaml

def claimTargets : Surface.ClaimKind → Surface.Targets → Surface.Targets
  | .lemma, .all | .theorem, .all => .nonExec
  | _, ts => ts

structure Signature where
  params : List String
  result : Core.Ty params.length
  deriving DecidableEq

abbrev Signature.scheme (sig : Signature) : Core.Scheme := ⟨sig.params.length, sig.result⟩

/-- Initial unqualified named types of Lem's scalar syntax. Their
carriers and primitive values are supplied by the selected policy. -/
def scalarTypes : List Core.TypeCtor :=
  ["unit", "bit", "char", "string", "numeral"].map fun x => ⟨[], x, 0, 0⟩

def validBuiltins (cs : List Core.TypeCtor) : Bool :=
  decide (cs.map (·.name)).Nodup && cs.all (fun c =>
    c.modulePath.isEmpty && !c.name.isEmpty && !(["nat", "bool", "list"] : List String).contains c.name)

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
  adapted : Bool := false
  typeNames : List String := []
  builtins : List String := []

namespace Scope

def key (s : Scope) (x : String) : Key := s.path ++ [x]

def publish (s : Scope) (e : Namespace) : Scope :=
  {s with visible := s.visible.overlay e, exports := s.exports.overlay e}

def putModule (s : Scope) (x : String) (e : Namespace) : Scope :=
  {s.publish (.mk [] [] [(x, e)]) with modules := x :: s.modules}

def enter (s : Scope) (x : String) : Scope :=
  {path := s.key x, visible := s.visible, labels := s.labels, adapted := s.adapted, builtins := s.builtins}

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

/-- Names promised by an atomic adapter job. Values discharge matching
pending signatures. Constructor names must also occur in values. -/
structure Publication where
  values : List String := []
  types : List Core.TypeCtor := []
  constructors : List String := []
  metadata : List String := []
  subjects : List Key := []
  aliases : List (String × Key) := []
  pending : Option (String × Option String × Signature) := none
  typeReservations : List String := []
  deriving DecidableEq

def validKey (k : Key) : Bool := !k.isEmpty && k.all (!·.isEmpty)

def Publication.typeNames (p : Publication) : List String :=
  p.types.map (·.name) ++ p.typeReservations

def Publication.spellings (p : Publication) : List String :=
  p.values ++ p.aliases.map Prod.fst ++
    (p.pending.toList.flatMap fun (x, ascii, _) => x :: ascii.toList)

def Publication.valid (p : Publication) (s : Scope) : Bool :=
  decide p.spellings.Nodup && decide p.typeNames.Nodup &&
    (p.spellings ++ p.typeNames ++ p.metadata).all (!·.isEmpty) &&
    p.values.all (fun x => !s.defined.contains x && !s.aliases.contains x) &&
    p.constructors.all p.values.contains &&
    p.types.all (fun c => c.modulePath == s.path) &&
    p.typeNames.all (fun x => !s.typeNames.contains x && !s.builtins.contains x &&
      !(["nat", "bool", "list"] : List String).contains x) &&
    p.subjects.all validKey && p.aliases.all (fun (x, k) => s.available x && validKey k) &&
    p.pending.all (fun (x, ascii, sig) => s.available x && s.validAlias x ascii && decide sig.params.Nodup)

def Scope.install (s : Scope) (p : Publication) (d : Surface.DeclNode) : Scope :=
  let subjects := (p.typeNames ++ p.values ++ p.metadata).map s.key ++ p.subjects
  let symbols : Symbols := {
    types := p.types.map fun c => (c.name, c)
    constructors := p.constructors.map s.key
    sources := subjects.map fun k => (k, d)}
  let values := p.values.map (fun x => (x, s.key x)) ++ p.aliases
  let out := s.publish (.table [] values [] symbols)
  let out := {out with
    typeNames := p.typeNames ++ s.typeNames
    defined := p.values ++ s.defined
    aliases := p.aliases.map Prod.fst ++ s.aliases
    pending := s.pending.filter (fun e => !p.values.contains e.1)}
  let out := match p.pending with
    | none => out
    | some (x, ascii, sig) => out.specify x ascii sig
  {out with path := s.path, adapted := s.adapted}

end Silmaril.Logic.Lem.Elaboration
