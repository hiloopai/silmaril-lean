module

public import Silmaril.Formats.Cbor.Drisl.Model.Defs

@[expose] public section

namespace Silmaril.Formats.Dasl.Masl

open Silmaril.Formats
open Silmaril.Formats.Cbor.Drisl

/-! MASL 2026-11-20, the stabilising specification at https://dasl.ing/masl.html.

The model keeps arbitrary fields in the existing ordered DRISL tree. Only the
exact, case-sensitive names that MASL reserves are interpreted, so applications
can add namespaced metadata without losing it.

Three layers are kept apart:

* **Strict authoring validation** (`validate`, alias `authoringValid`): every
  requirement MASL places on a document's author, plus the value types of its
  Lexicon. A document failing it is non-conforming, not necessarily unusable.
* **Consumer semantics** (`effective?`): what a conforming consumer acts on. It
  applies the MASL "must ignore" rules: top-level `src` in Bundle Mode, root
  HTTP headers in Bundle Mode, headers spelled with other casing, unsupported
  headers such as `content-encoding`, and `sourcemap` / `speculation-rules`
  values that do not name another resource. Ignoring a header never makes the
  bundle unusable.
* **Context obligations**: the CAR header requirements (`carHeader?`), which
  have no meaning in MASL itself, and Web Tiles / AT rules in `Tile.lean`.

Links are read through a `Profile`, so the same checks serve tag-42 DRISL links
and other representations (the AT blob form in `Tile.lean`). -/

abbrev Cid := Cbor.Drisl.Cid .any
abbrev Scalar := Cbor.Drisl.Scalar Cbor.Drisl.Number Cid
abbrev Value := Cbor.Drisl.Ordered Cid

/-! ## Tree access

Local, exposed list views of the DRISL tree, so the kernel can evaluate the
checks on concrete documents. -/

/-- The members of an object tail (empty for other sorts). Indexed so that
the recursion is structural and reduces in the kernel. -/
def members : {index : JsonIx} → RawSyn String Scalar index → List (String × Value)
  | _, .objCons key value tail => (key, value) :: members tail
  | _, _ => []
termination_by structural _ tail => tail

/-- The items of an array tail (empty for other sorts). -/
def items : {index : JsonIx} → RawSyn String Scalar index → List Value
  | _, .cons head tail => head :: items tail
  | _, _ => []
termination_by structural _ tail => tail

/-- No key repeats (a Bool check the kernel evaluates). -/
def distinct : List String → Bool
  | [] => true
  | key :: rest => !rest.contains key && distinct rest

def objectEntries : Value → Option (List (String × Value))
  | .map entries => some (members entries)
  | _ => none

def wellFormed? : {index : JsonIx} → RawSyn String Scalar index → Bool
  | _, .scalar _ => true
  | _, .list values => wellFormed? values
  | _, .map entries => distinct ((members entries).map Prod.fst) && wellFormed? entries
  | _, .nil => true
  | _, .cons head tail => wellFormed? head && wellFormed? tail
  | _, .objNil => true
  | _, .objCons _ value tail => wellFormed? value && wellFormed? tail

/-- The value of a member that occurs exactly once. -/
def member (entries : List (String × Value)) (name : String) : Option Value :=
  match entries.filter (fun entry => entry.1 == name) with
  | [(_, value)] => some value
  | _ => none

def scalar : Value → Option Scalar
  | .scalar value => some value
  | _ => none

/-- A DRISL link: CBOR tag 42 over the binary CID. -/
def link? : Value → Option Cid
  | .scalar (.link cid) => some cid
  | _ => none

def string? : Value → Option String
  | .scalar (.data (.string value)) => some value
  | _ => none

def integer? : Value → Option Integer
  | .scalar (.data (.number (.integer value))) => some value
  | _ => none

/-- A non-negative integer, as a natural number. -/
def natural? : Value → Option Nat
  | .scalar (.data (.number (.integer (.uint value)))) => some value.toNat
  | _ => none

def isOne : Value → Bool
  | .scalar (.data (.number (.integer (.uint value)))) => value == 1
  | _ => false

def arrayValues : Value → Option (List Value)
  | .list values => some (items values)
  | _ => none

def allLinks : Value → Bool
  | .list values => (items values).all (link? · |>.isSome)
  | _ => false

/-- The JSON readability convention `{ "$link": "b…" }` (MASL examples, AT
JSON). It is a map holding a base32 string, never a tag-42 link, and is not
how DRISL encodes a link. -/
def jsonLink? (value : Value) : Option Cid := do
  let [("$link", text)] ← objectEntries value | none
  (Cid.codec .any).read? (← string? text)

def path (value : String) : Bool := "/".toList.isPrefixOf value.toList

/-! ## Link profiles -/

/-- How a document represents links: `link` reads `prev`, `roots` and
single-mode `src`; `src` reads a resource entry's `src`. -/
structure Profile where
  link : Value → Option Cid
  src : Value → Option Cid

/-- Plain MASL in DRISL: every link is tag 42. -/
def drisl : Profile := ⟨link?, link?⟩

/-! ## Strict authoring validation -/

structure Resource where
  path : String
  src : Cid
  metadata : Value

def resourceEntryWith (profile : Profile) (entry : String × Value) : Option Resource := do
  let metadata := entry.2
  let fields ← objectEntries metadata
  let src ← member fields "src"
  let cid ← profile.src src
  pure ⟨entry.1, cid, metadata⟩

def resourceEntriesWith (profile : Profile) (value : Value) : Option (List Resource) := do
  let entries ← objectEntries value
  if entries.all (fun entry => path entry.1) then
    entries.mapM (resourceEntryWith profile)
  else none

def resourceEntry : String × Value → Option Resource := resourceEntryWith drisl
def resourceEntries : Value → Option (List Resource) := resourceEntriesWith drisl

def resourcePaths (resources : List Resource) : List String := resources.map Resource.path

/-- The HTTP response headers MASL lists as supported, in their only valid
(lowercase) spelling. `content-encoding` is deliberately absent. -/
def supportedHeaders : List String :=
  ["content-disposition", "content-language", "content-security-policy", "content-type", "link",
    "permissions-policy", "referrer-policy", "service-worker-allowed", "sourcemap",
    "speculation-rules", "supports-loading-mode", "x-content-type-options"]

/-- Headers whose value must name another entry of the `resources` map. -/
def targetHeaders : List String := ["sourcemap", "speculation-rules"]

/-- `target` names another resource: present among `paths` and not `self`. -/
def targetOK (paths : List String) (self target : String) : Bool :=
  target != self && paths.contains target

/-- Authoring: every present `sourcemap` / `speculation-rules` is a string
naming another resource. -/
def crossResourceHeaders (resources : List Resource) : Bool :=
  resources.all fun resource =>
    let fields := (objectEntries resource.metadata).getD []
    let check (name : String) : Bool :=
      match member fields name with
      | none => true
      | some value =>
          match string? value with
          | some target => targetOK (resourcePaths resources) resource.path target
          | none => false
    check "sourcemap" && check "speculation-rules"

/-- Authoring (Lexicon types): supported headers, where present, are strings. -/
def headerTypes (entries : List (String × Value)) : Bool :=
  entries.all fun entry => !supportedHeaders.contains entry.1 || (string? entry.2).isSome

def validateEntriesWith (profile : Profile) (entries : List (String × Value)) : Bool :=
  let resources? := member entries "resources"
  let resources := resources?.bind (resourceEntriesWith profile)
  let optional (name : String) (check : Value → Bool) : Bool :=
    match member entries name with
    | none => true
    | some value => check value
  let srcOK := optional "src" fun value => (profile.link value).isSome
  let prevOK := optional "prev" fun value => (profile.link value).isSome
  let typeOK := optional "$type" fun value => string? value == some "ing.dasl.masl"
  let carOK := optional "version" isOne
  let rootsOK := optional "roots" fun value =>
    match arrayValues value with
    | some values => values.all (profile.link · |>.isSome)
    | none => false
  let modeOK := match resources with
    | none => resources?.isNone
    | some rs => rs.all (fun r => headerTypes ((objectEntries r.metadata).getD [])) &&
        crossResourceHeaders rs
  -- A root `sourcemap` / `speculation-rules` can never name another entry of
  -- the `resources` map: Single Mode has none, and Bundle Mode root headers are
  -- not resource headers.
  let rootTargetsOK := entries.all fun entry => !targetHeaders.contains entry.1
  srcOK && prevOK && typeOK && carOK && rootsOK && headerTypes entries && rootTargetsOK && modeOK

def validateWith (profile : Profile) (value : Value) : Bool :=
  if wellFormed? value then
    match objectEntries value with
    | some entries => validateEntriesWith profile entries
    | none => false
  else false

def validateEntries : List (String × Value) → Bool := validateEntriesWith drisl

/-- Strict authoring validation of plain (tag-42) MASL. A top-level `src`, if
present, must be a link even in Bundle Mode, where consumers ignore it. -/
def validate : Value → Bool := validateWith drisl

abbrev authoringValid : Value → Bool := validate

/-! ## Consumer semantics -/

inductive Mode where
  | single
  | bundle
  | neither
  deriving DecidableEq, Repr

/-- Bundle Mode whenever `resources` is present, even alongside `src`. -/
def classify (value : Value) : Option Mode :=
  match objectEntries value with
  | none => none
  | some entries =>
      let src := (member entries "src").isSome
      let resources := (member entries "resources").isSome
      if resources then some .bundle else if src then some .single else some .neither

abbrev Header := String × String

/-- The header a consumer acts on, if any. `self` is the resource's path, or
`none` at the root of a single-mode document, which has no `resources` map for a
`sourcemap` or `speculation-rules` target to name. -/
def effectiveHeader (paths : List String) (self : Option String) (entry : String × Value) :
    Option Header :=
  if supportedHeaders.contains entry.1 then
    match string? entry.2 with
    | none => none
    | some text =>
        if targetHeaders.contains entry.1 then
          match self with
          | some me => if targetOK paths me text then some (entry.1, text) else none
          | none => none
        else some (entry.1, text)
  else none

structure EffectiveResource where
  path : String
  src : Cid
  headers : List Header

/-- What a consumer uses. `src` is the effective single-mode resource; it is
`none` in Bundle Mode whatever the document wrote. `headers` are root headers,
meaningful only in Single Mode. -/
structure Effective where
  mode : Mode
  src : Option Cid
  headers : List Header
  resources : List EffectiveResource

def effectiveResource (profile : Profile) (paths : List String) (entry : String × Value) :
    Option EffectiveResource :=
  if path entry.1 then
    match objectEntries entry.2 with
    | none => none
    | some fields =>
        match (member fields "src").bind profile.src with
        | none => none
        | some src => some ⟨entry.1, src, fields.filterMap (effectiveHeader paths (some entry.1))⟩
  else none

/-- Consumer reading. Structural requirements without a defined fallback (an
object, a `resources` map of `/`-paths to objects with a `src`, a single-mode
`src` link) still reject; ignorable fields are dropped instead. -/
def effectiveWith (profile : Profile) (value : Value) : Option Effective :=
  if wellFormed? value then
    match objectEntries value with
    | none => none
    | some entries =>
        match member entries "resources" with
        | some resources =>
            match objectEntries resources with
            | none => none
            | some rs =>
                (rs.mapM (effectiveResource profile (rs.map Prod.fst))).map
                  fun resources => ⟨.bundle, none, [], resources⟩
        | none =>
            match member entries "src" with
            | some src => (profile.link src).map fun cid =>
                ⟨.single, some cid, entries.filterMap (effectiveHeader [] none), []⟩
            | none => some ⟨.neither, none, [], []⟩
  else none

def effective? : Value → Option Effective := effectiveWith drisl

def header? (headers : List Header) (name : String) : Option String :=
  (headers.find? (·.1 == name)).map (·.2)

def Effective.resource? (model : Effective) (target : String) : Option EffectiveResource :=
  model.resources.find? (·.path == target)

/-! ## Authoring-valid model (compatibility API) -/

/-- An authoring-valid document. `rawSrc` is the top-level `src` as written;
`src` is the effective one, `none` in Bundle Mode. -/
structure Model where
  value : Value
  mode : Mode
  rawSrc : Option Value
  src : Option Cid
  resources : List Resource

def model? (value : Value) : Option Model := do
  if !validate value then none else
    let entries ← objectEntries value
    let effective ← effective? value
    let resources ← match member entries "resources" with
      | none => pure []
      | some value => resourceEntries value
    pure ⟨value, effective.mode, member entries "src", effective.src, resources⟩

def parse? (bytes : List UInt8) : Option Model := do
  let value ← parseCbor? drislCbor (Cid.codec .any) bytes
  model? value

/-- Consumer reading of canonical DRISL bytes. -/
def parseEffective? (bytes : List UInt8) : Option Effective := do
  effective? (← parseCbor? drislCbor (Cid.codec .any) bytes)

def render? (model : Model) : Option (List UInt8) :=
  if validate model.value then renderCbor? drislCbor (Cid.codec .any) model.value else none

/-! ## CAR header context

MASL gives `version` and `roots` no meaning; a CAR header needs both
(https://dasl.ing/masl.html#using-masl-with-car, https://dasl.ing/car.html).
These obligations are separate from MASL validity and do not depend on any CAR
reader: block membership is passed in as a list of CIDs. -/

/-- The CAR v1 header obligations: `version` is integer 1 and `roots` is an
array of zero or more tag-42 CIDs and nothing else. -/
def carHeader? (value : Value) : Option (List Cid) := do
  let entries ← objectEntries value
  if !(member entries "version").any isOne then none else
    (← (member entries "roots").bind arrayValues).mapM link?

def carHeaderObligations (value : Value) : Bool := (carHeader? value).isSome

/-- A MASL document usable directly as a CAR v1 header. -/
def carHeaderValid (value : Value) : Bool := validate value && carHeaderObligations value

/-- Every effective resource is among the CAR's blocks (Web Tiles, "Tiles in
CAR"). Roots need not appear in `resources`, nor the reverse. -/
def resourcesIn (blocks : List Cid) (model : Effective) : Bool :=
  model.resources.all fun resource => blocks.contains resource.src

end Silmaril.Formats.Dasl.Masl
