module

public meta import Lean.Elab.Term
meta import Lean.OriginalConstKind
meta import Lean.Util.Sorry

namespace Silmaril.SliceCert

/-- Checked half-open bounds in the address space selected by a named record. -/
@[expose] public def BoundsHold (start stop extent : Nat) : Prop :=
  start ≤ stop ∧ stop ≤ extent

public theorem bounds_of_extent_eq {start stop extent size : Nat}
    (extent_eq : extent = size) (ordered : start ≤ stop) (fits : stop ≤ size) :
    BoundsHold start stop extent :=
  ⟨ordered, extent_eq.symm ▸ fits⟩

public meta section

open Lean

/-- A versioned interpretation chosen by the producer. -/
structure Profile where
  interpretation : Name
  version : Nat
  deriving BEq, Hashable

/-- The operation and its typed arguments after the root. The pilot uses monomorphic
operations and roots. Constructor-built paths keep their argument types and constructors. -/
structure Path where
  op : Name
  args : Array Expr
  deriving BEq, Hashable

def Path.apply (path : Path) (root : Name) : Expr :=
  mkAppN (mkApp (mkConst path.op) (mkConst root)) path.args

inductive LookupKind where
  | segment
  | composition
  deriving BEq, Hashable

structure LookupKey where
  root : Name
  profile : Profile
  path : Path
  kind : LookupKind
  deriving BEq, Hashable

structure NamedKey where
  root : Name
  path : Path
  addressSpace : Name
  deriving BEq, Hashable

/-- The extent operation takes the root and returns a Nat in the named address space.
The witness is a theorem of `BoundsHold start stop (extentOp root)`. -/
structure Bounds where
  start : Nat
  stop : Nat
  extentOp : Name
  theoremName : Name

/-- The equation selects the value declaration directly or under constructors of the producer's
choice. The declaration and both theorem names are fully qualified. -/
structure NamedRecord where
  valueDecl : Name
  rhs : Expr
  equation : Name
  bounds : Bounds

private partial def normalize (expr : Expr) : Expr :=
  expr.replace fun e =>
    match e with
    | .mdata _ body => some (normalize body)
    | _ => do
      let args ← e.app3? ``OfNat.ofNat
      let (type, numeral, inst) := args
      let val ← numeral.rawNatLit?
      if type.isConstOf ``Nat && inst == mkApp (mkConst ``instOfNatNat) numeral then
        some (mkRawNatLit val)
      else none

private def Path.normalized (path : Path) : Path :=
  { path with args := path.args.map normalize }

private def LookupKey.normalized (key : LookupKey) : LookupKey :=
  { key with path := key.path.normalized }

private def NamedKey.normalized (key : NamedKey) : NamedKey :=
  { key with path := key.path.normalized }

def LookupKey.lhs (key : LookupKey) : Expr := key.path.apply key.root

private def LookupKey.describe (key : LookupKey) : MessageData :=
  let kind := match key.kind with | .segment => "segment" | .composition => "composition"
  m!"{key.profile.interpretation}@{key.profile.version} {kind} {key.lhs}"

private def NamedKey.describe (key : NamedKey) : MessageData :=
  m!"{key.addressSpace} {key.path.apply key.root}"

private def checkLabel (label : Name) : CoreM Unit := do
  if label.isAnonymous then throwError "slice certificate requires an explicit scope name"

private def theoremType (name : Name) : CoreM Expr := do
  let env ← getEnv
  let some info := env.find? name
    | throwError "slice certificate `{name}` must be a public monomorphic theorem"
  unless !isPrivateName name && wasOriginallyTheorem env name && info.levelParams.isEmpty do
    throwError "slice certificate `{name}` must be a public monomorphic theorem"
  return info.type

-- Registration runs after the producer's declaration commands. A header announced by Lean's
-- asynchronous elaborator is insufficient until its proof has reached the kernel environment.
private def checkLocalProof (name : Name) : CoreM Unit := do
  let env ← getEnv
  if (env.getModuleIdxFor? name).isNone then
    let some (.thmInfo info) := env.toKernelEnv.find? name
      | throwError "slice certificate `{name}` has no checked theorem body"
    if info.value.hasSorry then
      throwError "slice certificate `{name}` has an admitted proof"

private def checkEquation (name : Name) (lhs rhs : Expr) : CoreM Unit := do
  let type ← theoremType name
  unless type.eq?.any (fun (_, left, right) =>
      normalize left == normalize lhs && normalize right == normalize rhs) do
    throwError "slice certificate `{name}` must prove {lhs} = {rhs}"

private def closed (e : Expr) : Bool :=
  !e.hasLooseBVars && !e.hasFVar && !e.hasMVar && !e.hasLevelParam

private def checkClosed (e : Expr) : CoreM Unit := do
  unless closed e do throwError "slice certificate schema must be closed: {e}"

private structure LookupEntry where
  key : LookupKey
  rhs : Expr
  theoremName : Name

private structure NamedEntry where
  key : NamedKey
  record : NamedRecord

private def insertEntry {κ α : Type} [BEq κ] [Hashable κ]
    (index : Std.HashMap κ (Array α)) (key : κ) (entry : α) : Std.HashMap κ (Array α) :=
  index.alter key fun entries => some ((entries.getD #[]).push entry)

private def insertLookup (index : Std.HashMap LookupKey (Array LookupEntry)) (entry : LookupEntry) :=
  insertEntry index entry.key entry

private def insertNamed (index : Std.HashMap NamedKey (Array NamedEntry)) (entry : NamedEntry) :=
  insertEntry index entry.key entry

private initialize lookups :
    SimplePersistentEnvExtension LookupEntry (Std.HashMap LookupKey (Array LookupEntry)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := insertLookup
    addImportedFn := fun modules => modules.foldl (fun index entries => entries.foldl insertLookup index) {}
  }

private initialize named :
    SimplePersistentEnvExtension NamedEntry (Std.HashMap NamedKey (Array NamedEntry)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := insertNamed
    addImportedFn := fun modules => modules.foldl (fun index entries => entries.foldl insertNamed index) {}
  }

private def isEndpoint (expr : Expr) : Bool :=
  (expr.getAppFn matches .const _ []) &&
    (expr.getAppArgs[0]?).any (fun arg => arg matches .const _ [])

/-- Register a closed equality for the exact keyed operation. Composition edges end in another
operation applied to a named root. The producer supplies the expected right side explicitly. -/
def registerLookup (key : LookupKey) (rhs : Expr) (theoremName : Name) : CoreM Unit :=
  withExporting do
    let key := key.normalized
    checkLabel key.profile.interpretation
    checkClosed key.lhs
    checkClosed rhs
    checkEquation theoremName key.lhs rhs
    checkLocalProof theoremName
    if key.kind == .composition && !isEndpoint (normalize rhs) then
      throwError "composition edge for {key.describe} must end at an operation on a named root"
    if (lookups.getState (← getEnv)).contains key then
      throwError "duplicate lookup certificate for {key.describe}"
    modifyEnv fun env => lookups.addEntry env ⟨key, normalize rhs, theoremName⟩

private def findLookup (key : LookupKey) : CoreM LookupEntry := do
  let key := key.normalized
  let some entries := (lookups.getState (← getEnv)).get? key
    | throwError "no lookup certificate for {key.describe}"
  let #[entry] := entries
    | throwError "conflicting lookup certificates for {key.describe}: {((entries.map (·.theoremName)).qsort Name.lt).toList}"
  checkEquation entry.theoremName key.lhs entry.rhs
  return entry

/-- Return the registered theorem constant. -/
def lookupProof (key : LookupKey) : CoreM Expr := do
  return mkConst (← findLookup key).theoremName

/-- Compose an explicitly ordered path within a single profile using checked equality
transitivity. Every intermediate key must be a composition edge and its right side must
match the next left side structurally. -/
def composeLookup (keys : Array LookupKey) (maxSteps : Nat := 32) : MetaM Expr := do
  let some first := keys[0]? | throwError "lookup composition requires at least one edge"
  unless keys.size ≤ maxSteps do
    throwError "lookup composition length {keys.size} exceeds the limit {maxSteps}"
  let mut previous ← findLookup first
  let mut proof := mkConst previous.theoremName
  for key in keys[1:] do
    unless key.profile == first.profile do
      throwError "lookup composition changes profile at {key.describe}"
    unless previous.key.kind == .composition && previous.rhs == normalize key.lhs do
      throwError "lookup composition boundary mismatch: {previous.rhs} does not lead to {key.describe}"
    previous ← findLookup key
    proof ← Meta.mkEqTrans proof (mkConst previous.theoremName)
  return proof

private partial def namesValue (env : Environment) (name : Name) (rhs : Expr) : Bool :=
  rhs.isConstOf name ||
    (rhs.getAppFn.constName?.any fun head => (env.find? head).any ConstantInfo.isCtor) &&
      rhs.getAppArgs.any (namesValue env name)

private def boundsType (root : Name) (bounds : Bounds) : Expr :=
  mkApp3 (mkConst ``BoundsHold) (mkNatLit bounds.start) (mkNatLit bounds.stop)
    (mkApp (mkConst bounds.extentOp) (mkConst root))

private def checkNamed (key : NamedKey) (record : NamedRecord) : CoreM Unit := do
  let env ← getEnv
  let some value := env.find? record.valueDecl
    | throwError "named subdefinition `{record.valueDecl}` must be a public monomorphic value declaration"
  let kind := getOriginalConstKind? env record.valueDecl
  unless !isPrivateName record.valueDecl && value.levelParams.isEmpty &&
      (kind matches some .defn | some .opaque) do
    throwError "named subdefinition `{record.valueDecl}` must be a public monomorphic value declaration"
  let lhs := key.path.apply key.root
  checkClosed lhs
  checkClosed record.rhs
  checkEquation record.equation lhs record.rhs
  unless namesValue env record.valueDecl (normalize record.rhs) do
    throwError "named subdefinition RHS must name `{record.valueDecl}` directly or under constructors"
  unless normalize (← theoremType record.bounds.theoremName) == normalize (boundsType key.root record.bounds) do
    throwError "bounds theorem `{record.bounds.theoremName}` must prove {boundsType key.root record.bounds}"

/-- Register a named subdefinition with a checked selection equation and bounds witness. -/
def registerNamed (key : NamedKey) (record : NamedRecord) : CoreM Unit := withExporting do
  let key := key.normalized
  checkLabel key.addressSpace
  checkNamed key record
  checkLocalProof record.equation
  checkLocalProof record.bounds.theoremName
  if (named.getState (← getEnv)).contains key then
    throwError "duplicate named subdefinition for {key.describe}"
  modifyEnv fun env => named.addEntry env ⟨key, { record with rhs := normalize record.rhs }⟩

/-- Retrieve a named subdefinition and its bounds, with the proof declarations still explicit. -/
def lookupNamed (key : NamedKey) : CoreM NamedRecord := do
  let key := key.normalized
  let some entries := (named.getState (← getEnv)).get? key
    | throwError "no named subdefinition for {key.describe}"
  let #[entry] := entries
    | throwError "conflicting named subdefinitions for {key.describe}: {((entries.map (·.record.equation)).qsort Name.lt).toList}"
  checkNamed key entry.record
  return entry.record

end

end Silmaril.SliceCert
