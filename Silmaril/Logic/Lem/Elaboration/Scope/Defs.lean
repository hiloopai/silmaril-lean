module

public import Silmaril.Logic.Lem.Elaboration.Scope.Profiles
public import Silmaril.Logic.Lem.Elaboration.Shape.Defs

/-! # Visible and exported Lem names -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration

def components (p : Surface.Path) : Key := p.root.val :: p.rest.map (·.val)

structure Signature where
  params : List String
  result : Core.Ty params.length
  deriving DecidableEq

abbrev Signature.scheme (sig : Signature) : Core.Scheme := ⟨sig.params.length, sig.result⟩

/-- A record selector or constructor before the parent's size indices
are known. Tuple boundaries and length expressions are both symbolic. -/
structure Shape.IndexedMember where
  parent : Core.TypeCtor
  body : Numeric.Ty parent.arity parent.numArity
  key : TupleShape.Symbolic.Key body
  deriving DecidableEq

namespace Shape.IndexedMember

def specialize (m : IndexedMember) (ν : Numeric.Assignment m.parent.numArity) : Binding :=
  ⟨⟨m.parent.arity, m.body.erase ν⟩, m.key.erase ν⟩

/-- The sizes come from this nominal occurrence, in declaration order.
Ordinary parameters remain rigid in the returned scheme. -/
def At (m : IndexedMember) {n} (a : Core.Ty n) (f : Binding) : Prop :=
  ∃ ν ts, a = .named m.parent ν ts ∧ f = m.specialize ν

def read (m : IndexedMember) {n} : (a : Core.Ty n) → Option {f // m.At a f}
  | .named c ν ts =>
    if h : c = m.parent then by
      subst c
      exact some ⟨m.specialize ν, ν, ts, rfl, rfl⟩
    else none
  | _ => none

end Shape.IndexedMember

/-- Constructor tags follow canonical keys even when visible spellings change.
The source declarations allow specialized adapters to recover their metadata. -/
structure Symbols where
  types : List (String × Core.TypeCtor) := []
  constructors : List Key := []
  /-- Installed primary families. Resolve spellings before consulting these planning hints. -/
  families : List Key := []
  unavailable : List (Key × Signature) := []
  sources : List (Key × Surface.DeclNode) := []
  /-- An explicit absence masks older entries for the same canonical key. -/
  schemeKeys : List (Key × Option Shape.Binding) := []
  typeBindings : List (String × Datatype.Source.Entry) := []
  /-- Record selectors have their own namespace, separate from values. -/
  fieldKeys : List (Key × Shape.Binding) := []
  /-- Classes share the type namespace. Preserve the defining key through reexports. -/
  typeReservations : List (String × Key) := []
  indexedFields : List (Key × Shape.IndexedMember) := []
  indexedConstructors : List (Key × Shape.IndexedMember) := []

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
    {types := incoming.symbols.types ++ before.symbols.types.filter
        (fun b => (incoming.symbols.typeBindings.lookup b.1).isNone &&
          (incoming.symbols.typeReservations.lookup b.1).isNone)
     constructors := incoming.symbols.constructors ++ before.symbols.constructors
     families := incoming.symbols.families ++ before.symbols.families
     unavailable := incoming.symbols.unavailable ++ before.symbols.unavailable
     schemeKeys := incoming.symbols.schemeKeys ++ before.symbols.schemeKeys
     fieldKeys := incoming.symbols.fieldKeys ++ before.symbols.fieldKeys
     indexedFields := incoming.symbols.indexedFields ++ before.symbols.indexedFields
     indexedConstructors := incoming.symbols.indexedConstructors ++ before.symbols.indexedConstructors
     sources := incoming.symbols.sources ++ before.symbols.sources
     typeBindings := incoming.symbols.typeBindings ++ before.symbols.typeBindings.filter
        (fun b => (incoming.symbols.types.lookup b.1).isNone &&
          (incoming.symbols.typeReservations.lookup b.1).isNone)
     typeReservations := incoming.symbols.typeReservations ++ before.symbols.typeReservations.filter
        (fun b => (incoming.symbols.types.lookup b.1).isNone &&
          (incoming.symbols.typeBindings.lookup b.1).isNone)}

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

/-- Consult this table only after lexical resolution. An imported module
carries the signatures of its nested modules and re-exported aliases. -/
def unavailableAt (ns : Namespace) (k : Key) : Option Signature :=
  ns.symbols.unavailable.lookup k <|> ns.modules.findSome? (fun m => m.2.symbols.unavailable.lookup k)

mutual
/-- Search by canonical identity after lexical resolution. Stop at the
first declaration, even if it has no key or its scheme is incompatible. -/
def schemeSlot (k : Key) : Namespace → Option (Option Shape.Binding)
  | .table _ _ ms syms => syms.schemeKeys.lookup k <|> moduleSlot k ms
termination_by structural ns => ns

def moduleSlot (k : Key) : List (String × Namespace) → Option (Option Shape.Binding)
  | [] => none
  | (_, ns) :: ms => schemeSlot k ns <|> moduleSlot k ms
termination_by structural ms => ms
end

def schemeBinding (ns : Namespace) (k : Key) : Option Shape.Binding :=
  (schemeSlot k ns).join

def schemeKey (ns : Namespace) (k : Key) (s : Core.Scheme) : Option (Shape.Scheme s) :=
  (ns.schemeBinding k).bind (·.at? s)

/-- Type information for inactive bodies. No Core constant accompanies it. -/
def unavailable (ns : Namespace) (k : Key) : Option Core.Scheme :=
  (ns.unavailableAt k).map Signature.scheme

/-- Types have a separate namespace. Value prefixes cannot hide them. -/
def typeAt (ns : Namespace) : Key → Option Core.TypeCtor
  | [] => none
  | [x] => ns.symbols.types.lookup x
  | x :: y :: xs => (ns.modules.lookup x).bind fun m => m.typeAt (y :: xs)

/-- A frozen abbreviation or mixed nominal parameter profile. -/
def typeBindingAt (ns : Namespace) : Key → Option Datatype.Source.Entry
  | [] => none
  | [x] => ns.symbols.typeBindings.lookup x
  | x :: y :: xs => (ns.modules.lookup x).bind fun m => m.typeBindingAt (y :: xs)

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

def fieldNames (ds : List Surface.TypeDef) : List String :=
  ds.flatMap fun d => match d.body with | .record xs => xs.map (·.1.val) | _ => []

/-- Fields have a separate namespace in Lem. A field prefix takes
precedence over a module prefix when splitting projections. -/
def localField (ns : Namespace) (x : String) : Option Key :=
  ns.symbols.sources.findSome? fun (k, node) => match node with
    | .types ds => if k.getLast? == some x && (fieldNames ds).contains x then some k else none
    | .directive (.asciiRep .all .field _ name) => if name == x then some k else none
    | _ => none

def fieldAt (ns : Namespace) : Key → Option Key
  | [] => none
  | [x] => localField ns x
  | x :: y :: xs => (ns.modules.lookup x).bind fun m => fieldAt m (y :: xs)

/-- Use the module and canonical field chosen by ordinary selector
resolution. A same-named value cannot supply or shadow this key. -/
def HasSelector (ns : Namespace) (p : Surface.Path) (f : Shape.Binding) : Prop :=
  ∃ k m, ns.fieldAt (components p) = some k ∧
    ns.ContainsModule (components p).dropLast m ∧ m.symbols.fieldKeys.lookup k = some f

def fieldBinding (ns : Namespace) (p : Surface.Path) : Option {f // ns.HasSelector p f} :=
  match hk : ns.fieldAt (components p) with
  | none => none
  | some k => do
    let ⟨m, hm⟩ ← ns.moduleAt (components p).dropLast
    match hf : m.symbols.fieldKeys.lookup k with
    | none => none
    | some f => return ⟨f, k, m, hk, hm, hf⟩

/-- The two field tables describe disjoint declarations. Never use a
sized entry to override a visible ordinary selector. -/
def HasSelectorAt (ns : Namespace) (p : Surface.Path) {n} (a : Core.Ty n) (f : Shape.Binding) : Prop :=
  ∃ k m, ns.fieldAt (components p) = some k ∧ ns.ContainsModule (components p).dropLast m ∧
    (m.symbols.fieldKeys.lookup k = some f ∨
      m.symbols.fieldKeys.lookup k = none ∧ ∃ b, m.symbols.indexedFields.lookup k = some b ∧ b.At a f)

theorem HasSelector.at {ns : Namespace} {p f n} (h : ns.HasSelector p f) (a : Core.Ty n) :
    ns.HasSelectorAt p a f :=
  let ⟨k, m, hk, hm, hf⟩ := h
  ⟨k, m, hk, hm, .inl hf⟩

/-- Like `fieldBinding`, also specializing indexed selectors at the
known nominal parent. No guessed sizes enter the field key. -/
def fieldBindingAt (ns : Namespace) (p : Surface.Path) {n} (a : Core.Ty n) :
    Option {f // ns.HasSelectorAt p a f} :=
  match hk : ns.fieldAt (components p) with
  | none => none
  | some k => do
    let ⟨m, hm⟩ ← ns.moduleAt (components p).dropLast
    match hf : m.symbols.fieldKeys.lookup k with
    | some f => return ⟨f, k, m, hk, hm, .inl hf⟩
    | none =>
      match hb : m.symbols.indexedFields.lookup k with
      | none => none
      | some b =>
        let ⟨f, h⟩ ← b.read a
        return ⟨f, k, m, hk, hm, .inr ⟨hf, b, hb, h⟩⟩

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
  /-- Local promises only. Opening another module cannot replace them. -/
  pendingKeys : List (String × Shape.Binding) := []
  /-- Planning hints for the selected target, never evidence of a representation. -/
  undefinedKeys : List Key := []
  pendingUndefined : List (String × Signature) := []
  pendingTypes : List (String × Surface.Ty) := []
  pendingFamilies : List (String × Numeric.Source.Signature) := []
  familySpecs : List (String × (Namespace × Surface.Scheme)) := []
  labels : List String := []
  adapted : Bool := false
  typeNames : List String := []
  builtins : List String := []
  /-- The file being linked, even in a continuation over prepared imports. -/
  sourceFile : Option Surface.File := none
  /-- Original siblings in this lexical block, including inactive declarations. -/
  block : List Surface.Decl := []
  /-- Current declaration followed by its original siblings yet to be checked. -/
  remaining : List Surface.Decl := []

namespace Scope

/-- Finish one original declaration, regardless of its number of bindings. -/
abbrev advance (s out : Scope) : Scope :=
  {out with sourceFile := s.sourceFile, block := s.block, remaining := s.remaining.tail}

def key (s : Scope) (x : String) : Key := s.path ++ [x]

def publish (s : Scope) (e : Namespace) : Scope :=
  {s with visible := s.visible.overlay e, exports := s.exports.overlay e}

def putModule (s : Scope) (x : String) (e : Namespace) : Scope :=
  s.advance {s.publish (.table [] [] [(x, e)] {unavailable := e.symbols.unavailable}) with modules := x :: s.modules}

def enter (s : Scope) (x : String) (body : List Surface.Decl := []) : Scope :=
  {path := s.key x, visible := s.visible, labels := s.labels, adapted := s.adapted,
   builtins := s.builtins, undefinedKeys := s.undefinedKeys, sourceFile := s.sourceFile,
   block := body, remaining := body}

def leave (s : Scope) (x : String) (child : Scope) : Scope :=
  {s.putModule x child.exports with labels := child.labels}

def available (s : Scope) (x : String) : Bool :=
  !(s.defined.contains x || s.aliases.contains x || s.inactiveNames.contains x ||
    (s.pending.lookup x).isSome || (s.pendingFamilies.lookup x).isSome || (s.pendingUndefined.lookup x).isSome)

/-- Forward spellings can refer only to a pending primary in this block. -/
def promised (s : Scope) (x : String) : Bool :=
  (s.pending.lookup x).isSome || (s.pendingFamilies.lookup x).isSome

def validAlias (s : Scope) (x : String) : Option String → Bool
  | none => true
  | some y => match y.toList with
    | [] => false
    | c :: cs => c.isAlpha && cs.all (fun a => a.isAlphanum || a == '_') &&
        y != x && s.available y

/-- A specification's optional ASCII spelling refers to the *same* symbol. -/
def specify (s : Scope) (x : String) (ascii : Option String) (sig : Signature)
    (source : Option Surface.Ty := none) (shape : Option Shape.Binding := none) : Scope :=
  let names := (x :: ascii.toList).map fun y => (y, s.key x)
  s.advance {s.publish (.table [] names [] {schemeKeys := [(s.key x, shape)]}) with
    pendingKeys := shape.toList.map (x, ·) ++ s.pendingKeys.filter (fun e => e.1 != x)
    pendingTypes := source.toList.map (x, ·) ++ s.pendingTypes
    pending := (x, sig) :: s.pending, aliases := ascii.toList ++ s.aliases}

def promisedKey (s : Scope) (x : String) : Option Shape.Binding :=
  if (s.pending.lookup x).isSome then s.pendingKeys.lookup x else none

def bindKey (s : Scope) (x : String) (key : Option Shape.Binding) : Scope :=
  s.advance {s.publish (.table [] [(x, s.key x)] [] {schemeKeys := [(s.key x, key)]}) with
    pendingKeys := s.pendingKeys.filter (fun e => e.1 != x)
    defined := x :: s.defined
    pendingTypes := s.pendingTypes.filter (fun e => e.1 != x)
    pending := s.pending.filter (fun e => e.1 != x)}

def bind (s : Scope) (x : String) : Scope := s.bindKey x (s.promisedKey x)

def useModules (s : Scope) (a : Surface.ModuleAction) (ms : List Namespace) : Scope :=
  let next := match a with
    | .importOnly => s
    | .openOnly | .openImport => {s with visible := ms.foldl Namespace.overlay s.visible}
    | .includeOnly | .includeImport => ms.foldl publish s
  s.advance <| match a with
  | .importOnly | .openImport | .includeImport =>
    {next with requests := ms.map Namespace.identity ++ s.requests}
  | .openOnly | .includeOnly => next

end Scope

/-- Names promised by an atomic adapter job. Values discharge matching
pending signatures. Constructor names must also occur in values. -/
structure Publication where
  values : List String := []
  /-- Plain scheme before dictionary passing. The producing rule must
  justify this key in the original declaring scope. -/
  schemeKeys : List (String × Shape.Binding) := []
  types : List Core.TypeCtor := []
  constructors : List String := []
  metadata : List String := []
  subjects : List Key := []
  aliases : List (String × Key) := []
  pending : Option (String × Option String × Signature) := none
  typeReservations : List String := []
  typeBindings : List (String × Datatype.Source.Entry) := []
  families : List String := []
  pendingFamily : Option (String × Option String × Numeric.Source.Signature) := none
  /-- Fresh spelling and local primary. Immediate aliases still require a
  preceding symbol or one supplied by this very job. -/
  pendingAliases : List (String × String) := []
  /-- Reserve only the spellings of an original val. A cross-block
  representation policy must prove discharge at the batch boundary. -/
  forwardSpec : Option (String × Option String) := none
  /-- Only on an original val. The source type is checked in the preceding scope. -/
  unavailable : Option (String × Option String × Signature) := none
  /-- Unaliased class-qualified val. The original constraints remain in
  the stored source. Only the plain scheme goes in the type-only table. -/
  qualifiedUnavailable : Option (String × Signature) := none
  awaitUndefined : Bool := false
  confirmsUndefined : Option String := none
  unavailableAliases : List (String × Key) := []
  fieldKeys : List (String × Shape.Binding) := []
  indexedFields : List (String × Shape.IndexedMember) := []
  indexedConstructors : List (String × Shape.IndexedMember) := []
  deriving DecidableEq

def validKey (k : Key) : Bool := !k.isEmpty && k.all (!·.isEmpty)

def Publication.typeNames (p : Publication) : List String :=
  let nominal := p.types.map (·.name)
  nominal ++ p.typeReservations ++ (p.typeBindings.map Prod.fst).filter (!nominal.contains ·)

/-- A nominal profile must expand to exactly the advertised head.
A transparent alias publishes just the binding. -/
def Publication.validBindings (p : Publication) (s : Scope) : Bool :=
  decide (p.typeBindings.map Prod.fst).Nodup && p.typeBindings.all fun (x, e) =>
    let q := e.params
    decide q.types.Nodup && decide q.lengths.Nodup &&
    q.order.count .ty == q.types.length && q.order.count .length == q.lengths.length &&
    (p.types.find? (·.name == x)).all (fun c =>
      decide (q.head s.path x = c) && decide (e = q.nominal s.path x))

def Publication.spellings (p : Publication) : List String :=
  p.values ++ p.families ++ p.aliases.map Prod.fst ++ p.pendingAliases.map Prod.fst ++
    (p.pendingFamily.toList.flatMap fun (x, ascii, _) => x :: ascii.toList) ++
    (p.pending.toList.flatMap fun (x, ascii, _) => x :: ascii.toList) ++
    (p.unavailable.toList.flatMap fun (x, ascii, _) => x :: ascii.toList) ++
    p.qualifiedUnavailable.toList.map Prod.fst ++ p.unavailableAliases.map Prod.fst ++
    p.forwardSpec.toList.flatMap (fun (x, y) => x :: y.toList)

/-- A key can only describe a primary introduced by this job.
A signed value inherits the original grouping, including its absence. -/
def Publication.validKeys (p : Publication) (s : Scope) : Bool :=
  decide (p.fieldKeys.map Prod.fst ++ p.indexedFields.map Prod.fst).Nodup &&
  p.fieldKeys.all (p.metadata.contains ·.1) &&
  p.indexedFields.all (fun (x, m) => p.metadata.contains x && p.types.contains m.parent) &&
  decide (p.indexedConstructors.map Prod.fst).Nodup &&
  p.indexedConstructors.all (fun (x, m) =>
    p.constructors.contains x && p.families.contains x && p.types.contains m.parent) &&
  decide (p.schemeKeys.map Prod.fst).Nodup && p.schemeKeys.all (fun (x, _) =>
    (p.pending.map Prod.fst == some x) || (p.forwardSpec.map Prod.fst == some x) ||
      (p.values.contains x && (s.pending.lookup x).isNone))

def Publication.valid (p : Publication) (s : Scope) : Bool :=
  decide p.spellings.Nodup && decide p.typeNames.Nodup &&
    (p.spellings ++ p.typeNames ++ p.metadata).all (!·.isEmpty) &&
    p.validBindings s && p.validKeys s &&
    p.forwardSpec.all (fun (x, y) => validKey (s.key x) && s.available x && s.validAlias x y) &&
    p.unavailable.all (fun (x, ascii, sig) => validKey (s.key x) && s.available x &&
      s.validAlias x ascii && decide sig.params.Nodup) &&
    p.qualifiedUnavailable.all (fun (x, sig) => validKey (s.key x) && s.available x &&
      decide sig.params.Nodup) &&
    p.unavailableAliases.all (fun (x, k) =>
      (s.available x || (s.aliases.contains x && s.exports.values.lookup x == some k)) &&
      validKey k && (s.visible.unavailableAt k).isSome) &&
    p.values.all (fun x => !s.defined.contains x && !s.aliases.contains x && (s.pendingFamilies.lookup x).isNone) &&
    p.families.all (fun x => !s.defined.contains x && !s.aliases.contains x && (s.pending.lookup x).isNone) &&
    p.pendingFamily.all (fun (x, ascii, sig) => s.available x && s.validAlias x ascii &&
      decide sig.params.types.Nodup && decide sig.params.sizes.Nodup) &&
    p.constructors.all (p.values ++ p.families).contains &&
    p.types.all (fun c => c.modulePath == s.path) &&
    p.typeNames.all (fun x => !s.typeNames.contains x && !s.builtins.contains x &&
      !(["bool", "list"] : List String).contains x &&
      (x != "nat" || (!s.path.isEmpty && (p.typeBindings.lookup x).isSome))) &&
    p.subjects.all validKey && p.aliases.all (fun (x, k) => s.available x && validKey k) &&
    p.pending.all (fun (x, ascii, sig) => s.available x && s.validAlias x ascii && decide sig.params.Nodup) &&
    p.pendingAliases.all (fun (y, x) => s.available y && validKey (s.key x) && s.promised x)

/-- Export just the shape of the aliased selector, even if its module
is only imported. Field lookup uses the canonical subject in `sources`. -/
def Namespace.aliasFieldKeys (ns : Namespace) (d : Surface.DeclNode) (subjects : List Key) :
    List (Key × Shape.Binding) × List (Key × Shape.IndexedMember) :=
  match d, subjects with
  | .directive (.asciiRep .all .field p _), [k] =>
    match ns.moduleAt (components p).dropLast with
    | some m => (((m.val.symbols.fieldKeys.lookup k).map (k, ·)).toList,
                 ((m.val.symbols.indexedFields.lookup k).map (k, ·)).toList)
    | none => ([], [])
  | _, _ => ([], [])

def Scope.install (s : Scope) (p : Publication) (d : Surface.DeclNode) : Scope :=
  let primary := p.qualifiedUnavailable.toList.map Prod.fst ++ p.values ++ p.families ++
    p.unavailable.toList.map Prod.fst
  let declared := p.unavailable.toList.map (fun (x, _, sig) => (x, sig))
  let unavailable := (p.qualifiedUnavailable.toList ++ declared).map (fun (x, sig) => (s.key x, sig)) ++
    p.unavailableAliases.filterMap (fun (_, k) => (s.visible.unavailableAt k).map (k, ·))
  let subjects := (p.typeNames ++ primary ++ p.metadata ++
    p.pendingFamily.toList.map Prod.fst).map s.key ++ p.subjects
  let fields := s.visible.aliasFieldKeys d p.subjects
  let symbols : Symbols := {
    unavailable := unavailable
    schemeKeys := ((p.forwardSpec.toList.map Prod.fst ++ primary).map fun x => (s.key x, s.promisedKey x <|> p.schemeKeys.lookup x)) ++
      p.aliases.filterMap (fun (_, k) => (s.visible.schemeSlot k).map (k, ·))
    fieldKeys := fields.1 ++ p.fieldKeys.map fun (x, b) => (s.key x, b)
    indexedFields := fields.2 ++ p.indexedFields.map fun (x, b) => (s.key x, b)
    indexedConstructors := p.indexedConstructors.map fun (x, b) => (s.key x, b)
    typeBindings := p.typeBindings
    typeReservations := p.typeReservations.map fun x => (x, s.key x)
    types := p.types.map fun c => (c.name, c)
    constructors := p.constructors.map s.key
    families := p.families.map s.key
    sources := subjects.map fun k => (k, d)}
  let reserved := p.pendingFamily.toList.flatMap fun (x, ascii, _) =>
    (x :: ascii.toList).map fun y => (y, s.key x)
  let alts := p.pendingFamily.toList.flatMap fun e => e.2.1.toList
  let aliases := p.aliases ++ p.pendingAliases.map (fun (y, x) => (y, s.key x)) ++
    p.unavailableAliases ++ p.unavailable.toList.flatMap (fun (x, ascii, _) => ascii.toList.map (·, s.key x))
  let forward := p.forwardSpec.toList.flatMap fun (x, y) => (x :: y.toList).map (·, s.key x)
  let values := primary.map (fun x => (x, s.key x)) ++ aliases ++ reserved ++ forward
  let out := s.publish (.table [] values [] symbols)
  let out := {out with
    typeNames := p.typeNames ++ s.typeNames
    defined := p.forwardSpec.toList.map Prod.fst ++ primary ++ s.defined
    aliases := aliases.map Prod.fst ++ alts ++ (p.forwardSpec.bind Prod.snd).toList ++ s.aliases
    pendingKeys := s.pendingKeys.filter (fun e => !p.values.contains e.1)
    pendingTypes := s.pendingTypes.filter (fun e => !p.values.contains e.1)
    pending := s.pending.filter (fun e => !p.values.contains e.1)}
  let out := match p.pending with
    | none => out
    | some (x, ascii, sig) => out.specify x ascii sig none (p.schemeKeys.lookup x)
  let remaining := s.pendingFamilies.filter (fun e => !p.families.contains e.1)
  let specs := match p.pendingFamily, d with
    | some (x, _, _), .spec _ _ ty => (x, (s.visible, ty)) :: s.familySpecs
    | _, _ => s.familySpecs
  s.advance {out with
    path := s.path, adapted := s.adapted, familySpecs := specs
    pendingUndefined := (if p.awaitUndefined then declared else []) ++
      s.pendingUndefined.filter (fun e => p.confirmsUndefined != some e.1)
    pendingFamilies := p.pendingFamily.toList.map (fun (x, _, sig) => (x, sig)) ++ remaining}

end Silmaril.Logic.Lem.Elaboration
