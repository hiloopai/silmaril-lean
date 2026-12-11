module

public import Init.Data.UInt

/-!
# Abstract Web Tiles foundations

This module records the parts of the DASL Web Tiles model that are useful to abstract
semantics. It deliberately represents already classified manifest data and CSP source
expressions. A byte parser, JavaScript semantics, and browser conformance model belong to
separate topics.

The source model is pinned in `docs/projects/numerics/web-tiles.md`.
-/

@[expose] public section

namespace Silmaril.Semantics.WebTiles

universe u

/-! ## Origins and resource entries -/

/-- A network origin, with the authority kept abstract. -/
structure NetworkOrigin where
  scheme : String
  host : String
  port : Nat
  deriving DecidableEq, Repr

/-- The origin assigned to one tile. Opaque origins are intentionally explicit. -/
inductive TileOrigin where
  | opaque (id : Nat)
  | network (origin : NetworkOrigin)
  deriving DecidableEq, Repr

/-- The source kinds needed by the tile CSP profile. -/
inductive ResourceSource where
  | local
  | blob
  | data
  | external (origin : NetworkOrigin)
  deriving DecidableEq, Repr

/-- A resource entry can remain raw or be supplied by a typed AST family. -/
inductive SubresourceAst (Ast : Type u) where
  | raw (bytes : List UInt8)
  | typed (tree : Ast)
  deriving Repr

/-- A manifest is parameterised by the AST family used by its resource consumers. -/
structure TileManifest (Ast : Type u) where
  name : String
  resources : List (String × SubresourceAst Ast)
  hasRoot : ∃ resource, ("/", resource) ∈ resources

/-! ## CSP grammar and matching -/

/-- Source expressions used by the tile CSP profile. This is a classified grammar node, not a
    parser for CSP header bytes. -/
inductive CspSource where
  | self
  | blob
  | data
  | unsafeInline
  | wasmUnsafeEval
  | host (origin : NetworkOrigin)
  deriving DecidableEq, Repr

/-- The fetch directives relevant to a tile execution context. -/
inductive FetchKind where
  | document
  | script
  | scriptAttr
  | style
  | form
  | manifest
  | object
  | base
  deriving DecidableEq, Repr

/-! These flags are the typed `sandbox` profile used by the Web Tiles context. -/
inductive SandboxFlag where
  | allowDownloads
  | allowForms
  | allowModals
  | allowPopups
  | allowPopupsToEscapeSandbox
  | allowSameOrigin
  | allowScripts
  deriving DecidableEq, Repr

/-- A typed CSP directive. Header serialization and tokenization are separate concerns. -/
inductive CspDirective where
  | defaultSrc (sources : List CspSource)
  | scriptSrc (sources : List CspSource)
  | scriptSrcAttr (sources : List CspSource)
  | styleSrc (sources : List CspSource)
  | formSrc (sources : List CspSource)
  | manifestSrc (sources : List CspSource)
  | objectSrc (sources : List CspSource)
  | baseUri (sources : List CspSource)
  deriving Repr

structure CspPolicy where
  directives : List CspDirective
  sandbox : List SandboxFlag

/-! An empty source list is an explicit deny-list. `none` means that the directive is absent. -/
def CspPolicy.explicitSources (p : CspPolicy) (kind : FetchKind) : Option (List CspSource) :=
  p.directives.findSome? (fun d => match kind, d with
    | .document, .defaultSrc s => some s
    | .script, .scriptSrc s => some s
    | .scriptAttr, .scriptSrcAttr s => some s
    | .style, .styleSrc s => some s
    | .form, .formSrc s => some s
    | .manifest, .manifestSrc s => some s
    | .object, .objectSrc s => some s
    | .base, .baseUri s => some s
    | _, _ => none)

def CspPolicy.sourcesFor (p : CspPolicy) (kind : FetchKind) : Option (List CspSource) :=
  match p.explicitSources kind with
  | some sources => some sources
  | none => match kind with
    | .scriptAttr => match p.explicitSources .script with
      | some sources => some sources
      | none => p.explicitSources .document
    | _ => p.explicitSources .document

/-- The abstract source match used by this foundation. Browser CSP matching has more grammar and
    URL canonicalisation rules and is outside this definition. -/
def CspSource.matches (_origin : TileOrigin) : CspSource → ResourceSource → Bool
  | .self, .local => true
  | .blob, .blob => true
  | .data, .data => true
  | .host expected, .external actual => expected == actual
  | _, _ => false

def CspPolicy.allows (p : CspPolicy) (origin : TileOrigin) (kind : FetchKind)
    (source : ResourceSource) : Bool :=
  match p.sourcesFor kind with
  | some sources => sources.any (fun token => token.matches origin source)
  | none => false

def standardSandbox : List SandboxFlag :=
  [ .allowDownloads
  , .allowForms
  , .allowModals
  , .allowPopups
  , .allowPopupsToEscapeSandbox
  , .allowSameOrigin
  , .allowScripts ]

/-- The CSP profile prescribed by the pinned Web Tiles source, represented as typed directives. -/
def standardCsp : CspPolicy :=
  { directives :=
      [ .defaultSrc [.self, .blob, .data]
      , .scriptSrc [.self, .blob, .data, .unsafeInline, .wasmUnsafeEval]
      , .scriptSrcAttr []
      , .styleSrc [.self, .blob, .data, .unsafeInline]
      , .formSrc [.self]
      , .manifestSrc []
      , .objectSrc []
      , .baseUri [] ]
    sandbox := standardSandbox }

/-! ## Host-mediated connections and typed execution environments -/

structure Endpoint where
  origin : TileOrigin
  channel : String
  deriving DecidableEq, Repr

structure ConnectionGrant where
  origin : TileOrigin
  channel : String
  deriving DecidableEq, Repr

def ConnectionGrant.allows (grant : ConnectionGrant) (endpoint : Endpoint) : Bool :=
  grant.origin == endpoint.origin && grant.channel == endpoint.channel

structure ConnectionPolicy where
  grants : List ConnectionGrant

def ConnectionPolicy.authorized (policy : ConnectionPolicy) (endpoint : Endpoint) : Bool :=
  policy.grants.any (fun grant => grant.allows endpoint)

structure HostApi (Request Response : Type u) where
  call : Request → Option Response

/-- The host is typed by its API and mediates requests against the connection allowlist. -/
structure TileEnvironment (Request Response : Type u) where
  origin : TileOrigin
  connections : ConnectionPolicy
  api : HostApi Request Response

def TileEnvironment.canConnect {Request Response : Type u}
    (env : TileEnvironment Request Response) (endpoint : Endpoint) : Bool :=
  env.connections.authorized endpoint

/-- The checked host invocation seam. The lower-level `HostApi.call` is supplied by the host,
    while tile semantics should use this operation so the connection policy is consulted. -/
def TileEnvironment.invoke {Request Response : Type u}
    (env : TileEnvironment Request Response) (endpoint : Endpoint) (request : Request) :
    Option Response :=
  if env.canConnect endpoint then env.api.call request else none

structure TileMachine (State Request Response : Type u) where
  step : TileEnvironment Request Response → State → Request → State × Option Response

end Silmaril.Semantics.WebTiles
