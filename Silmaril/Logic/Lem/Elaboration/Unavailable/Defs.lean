module

public import Silmaril.Logic.Lem.Classes.Source.Prefix
public import Silmaril.Logic.Lem.Directives.Check
public import Silmaril.Logic.Lem.Elaboration.Adapter.Defs

/-! # Lem signatures without an implementation on the selected target -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration.Unavailable

mutual

/-- A lexical hint for the val planner. Only local, preceding spellings
matter. The actual directive must still resolve in its own frozen scope.
Mutual structural recursion keeps nested imports reducible in the kernel. -/
def sites (t : Surface.Target) (path : Key) (names : List (String × String)) :
    List Surface.Decl → List Key
  | [] => []
  | ⟨_, .spec x ascii _⟩ :: ds =>
    sites t path (((x.val :: ascii.toList).map (·, x.val)) ++ names) ds
  | ⟨_, .directive (.asciiRep .all .function ⟨x, []⟩ y)⟩ :: ds =>
    sites t path ((names.lookup x.val).toList.map (y, ·) ++ names) ds
  | ⟨_, .directive (.termRep dst .function ⟨x, []⟩ _ .undefined)⟩ :: ds =>
    let keys := if dst == t then (names.lookup x.val).toList.map (fun n => path ++ [n]) else []
    keys ++ sites t path names ds
  | ⟨_, d⟩ :: ds => moduleSites t path d ++ sites t path names ds
termination_by structural ds => ds

/-- Child declarations start a new block of local promises. -/
def moduleSites (t : Surface.Target) (path : Key) : Surface.DeclNode → List Key
  | .moduleDef x body => sites t (path ++ [x.val]) [] body
  | _ => []
termination_by structural d => d

end

def specPub (x : String) (ascii : Option String) (sig : Signature) (await := false) : Publication :=
  {unavailable := some (x, ascii, sig), awaitUndefined := await}

def qualifiedPub (x : String) (sig : Signature) : Publication :=
  {qualifiedUnavailable := some (x, sig)}

def confirmPub (s : Scope) (x : String) : Publication :=
  {confirmsUndefined := some x, subjects := [s.key x]}

def aliasPub (k : Key) (name : String) : Publication :=
  {unavailableAliases := [(name, k)], subjects := [k]}

/-- Count formal slots in the lowered type, after expanding abbreviations. -/
def formals {n : Nat} : Core.Ty n → Nat
  | .arr _ b => formals b + 1
  | _ => 0

/-- Source rules independent of the planner. An empty representation locks
a preceding local signature. A source alias keeps its canonical identity. -/
inductive Effect (t : Surface.Target) (s : Scope) : Surface.DeclNode → Publication → Prop where
  | spec {n ascii ty sig await} : SpecifiesIn s.visible ty sig →
      Effect t s (.spec n ascii ty) (specPub n.val ascii sig await)
  | qualified {n ty sig} : Classes.Source.predicates ty ≠ [] →
      SpecifiesIn s.visible (Classes.Source.withoutClasses ty) sig →
      Effect t s (.spec n none ty) (qualifiedPub n.val sig)
  | confirm {dst n xs x sig} : (dst == t) → s.visible.values.lookup n.val = some (s.key x) →
      s.pendingUndefined.lookup x = some sig →
      Directives.operandsOK .function (formals sig.result) xs .undefined →
      Effect t s (.directive (.termRep dst .function ⟨n, []⟩ xs .undefined)) (confirmPub s x)
  | alias {p m x k name sig} : s.visible.ContainsModule (components p).dropLast m →
      (components p).getLast? = some x → m.values.lookup x = some k →
      s.visible.unavailableAt k = some sig → Directives.simpleAscii name →
      Effect t s (.directive (.asciiRep .all .function p name)) (aliasPub k name)

/-- Any policy advertising these fields must also pass the common source rules. -/
def required (p : Publication) (d : Surface.DeclNode) : Bool :=
  p.qualifiedUnavailable.isSome || p.unavailable.isSome || p.awaitUndefined || p.confirmsUndefined.isSome ||
    !p.unavailableAliases.isEmpty || (d matches .directive (.termRep _ .function _ _ .undefined))

abbrev CheckedEffect (t : Surface.Target) (s : Scope) (d : Surface.DeclNode) :=
  {p // Effect t s d p}

def confirm (t : Surface.Target) (s : Scope) (dst : Surface.Target)
    (n : Surface.Name) (xs : List Surface.Name) :
    Check (CheckedEffect t s (.directive (.termRep dst .function ⟨n, []⟩ xs .undefined))) := do
  let err := "undefined representation requires a preceding, unimplemented local val"
  let some k := s.visible.values.lookup n.val | reject n.span err
  let x := k.getLast?.getD ""
  if h : (dst == t) ∧ s.visible.values.lookup n.val = some (s.key x) then
    match found : s.pendingUndefined.lookup x with
    | none => reject n.span err
    | some sig =>
      if ok : Directives.operandsOK .function (formals sig.result) xs .undefined then
        return ⟨confirmPub s x, .confirm h.1 h.2 found ok⟩
      else reject n.span "invalid formals for undefined representation"
  else reject n.span err

def ascii (t : Surface.Target) (s : Scope) (p : Surface.Path) (name : String) :
    Option (Check (CheckedEffect t s (.directive (.asciiRep .all .function p name)))) := do
  let ⟨m, hm⟩ ← s.visible.moduleAt (components p).dropLast
  match hx : (components p).getLast? with
  | none => none
  | some x =>
    match hk : m.values.lookup x with
    | none => none
    | some k =>
      match hs : s.visible.unavailableAt k with
      | none => none
      | some _ =>
        if valid : Directives.simpleAscii name then
          return .ok ⟨aliasPub k name, .alias hm hx hk hs valid⟩
        else return reject p.root.span "invalid ASCII identifier"

def propose (t : Surface.Target) (s : Scope) (await : Bool) :
    (d : Surface.DeclNode) → Option (Check (CheckedEffect t s d))
  | .spec n ascii ty => some do
    let ⟨sig, h⟩ ← signatureIn s.visible (4 * ty.body.span.stop.offset + 1) ty
    return ⟨specPub n.val ascii sig await, .spec h⟩
  | .directive (.termRep dst .function ⟨n, []⟩ xs .undefined) => some (confirm t s dst n xs)
  | .directive (.asciiRep .all .function p name) => ascii t s p name
  | _ => none

/-- The lexical check fixes the body, spelling and entire publication.
A component justifying the installation must also check the constraints
against its class inventory. The generic adapter cannot install this form. -/
def qualified (t : Surface.Target) (s : Scope) (d : Surface.Decl) :
    Check (CheckedEffect t s d.val) :=
  match d with
  | ⟨span, .spec n none ty⟩ =>
    if hs : Classes.Source.predicates ty ≠ [] then do
      let ⟨sig, h⟩ ← signatureIn s.visible (4 * ty.body.span.stop.offset + 1) (Classes.Source.withoutClasses ty)
      return ⟨qualifiedPub n.val sig, .qualified hs h⟩
    else reject span "expected class constraints on the unavailable signature"
  | _ => reject d.span "expected an unaliased class-qualified signature"

def validate (t : Surface.Target) (s : Scope) (d : Surface.Decl) (p : Publication) :
    Check (PLift (required p d.val → Effect t s d.val p)) := do
  if needed : required p d.val then
    let some attempt := if p.qualifiedUnavailable.isSome then some (qualified t s d)
      else propose t s p.awaitUndefined d.val
      | reject d.span "unsupported unavailable publication"
    let ⟨q, hq⟩ ← attempt
    if h : q = p then return ⟨fun _ => h ▸ hq⟩
    else reject d.span "unavailable publication disagrees with source"
  else return ⟨fun h => (needed h).elim⟩

/-- This policy requires an actual selected empty representation.
Other policies may justify a missing implementation at a specific val. -/
def rules (t : Surface.Target) : Rules where
  target := t
  declaration w s d p v := Effect t s d.val p ∧ ((p.unavailable.isSome || p.qualifiedUnavailable.isSome) → p.awaitUndefined) ∧ v = w

def adapter (t : Surface.Target) (D : Core.TypeModel) : Adapter (rules t) D := fun _ i => {
  plan _ s d := do
    if let .spec x .. := d.val then guard (s.undefinedKeys.contains (s.key x.val))
    return (← propose t s true d.val).map Subtype.val
  install w hr _ s d p _ :=
    if ok : required p d.val ∧ ((p.unavailable.isSome || p.qualifiedUnavailable.isSome) → p.awaitUndefined) then
      some <| (validate t s d p).map fun h =>
        ⟨w, .id w, _, hr, i.rules.2.2.1 _ _ _ _ _ ⟨h.down ok.1, ok.2, rfl⟩⟩
    else none}

end Silmaril.Logic.Lem.Elaboration.Unavailable
