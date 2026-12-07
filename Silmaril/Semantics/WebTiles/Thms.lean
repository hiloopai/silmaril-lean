module

public import Silmaril.Semantics.WebTiles.Defs
import Silmaril.Proofs.Semantics.WebTiles.Basic

/-! # Web Tiles foundation theorems

These results concern the abstract allowlist model. They do not claim browser CSP or URL
conformance.
-/

@[expose] public section

namespace Silmaril.Semantics.WebTiles

universe u

theorem absent_grant_cannot_authorize
    (policy : ConnectionPolicy) (grant : ConnectionGrant)
    (endpoint : Endpoint) (h : grant ∉ policy.grants) :
    ¬ (grant ∈ policy.grants ∧ grant.allows endpoint = true) :=
  Silmaril.Proofs.Semantics.WebTiles.absent_grant_cannot_authorize policy grant endpoint h

theorem authorized_has_grant
    (policy : ConnectionPolicy) (endpoint : Endpoint)
    (h : policy.authorized endpoint = true) :
    ∃ grant ∈ policy.grants, grant.allows endpoint = true :=
  Silmaril.Proofs.Semantics.WebTiles.authorized_has_grant policy endpoint h

theorem no_grant_denies
    (policy : ConnectionPolicy) (endpoint : Endpoint)
    (h : ∀ grant ∈ policy.grants, grant.allows endpoint = false) :
    policy.authorized endpoint = false :=
  Silmaril.Proofs.Semantics.WebTiles.no_grant_denies policy endpoint h

theorem invoke_denied_of_unauthorized
    {Request Response : Type u} (env : TileEnvironment Request Response)
    (endpoint : Endpoint) (request : Request)
    (h : env.canConnect endpoint = false) :
    env.invoke endpoint request = none :=
  Silmaril.Proofs.Semantics.WebTiles.invoke_denied_of_unauthorized env endpoint request h

def defaultOnly : CspPolicy :=
  { directives := [.defaultSrc [.self]]
    sandbox := [] }

def explicitScript : CspPolicy :=
  { directives := [.defaultSrc [], .scriptSrc [.self]]
    sandbox := [] }

def explicitManifestAfterDefault : CspPolicy :=
  { directives := [.defaultSrc [.self], .manifestSrc []]
    sandbox := [] }

def explicitManifestBeforeDefault : CspPolicy :=
  { directives := [.manifestSrc [], .defaultSrc [.self]]
    sandbox := [] }

theorem default_fallback_allows_document :
    defaultOnly.allows (.opaque 1) .document .local = true := by
  decide

theorem default_fallback_allows_script :
    defaultOnly.allows (.opaque 1) .script .local = true := by
  decide

def scriptAttrFallback : CspPolicy :=
  { directives := [.scriptSrc [.self]]
    sandbox := [] }

theorem script_attr_falls_back_to_script :
    scriptAttrFallback.allows (.opaque 1) .scriptAttr .local = true := by
  decide

theorem explicit_script_overrides_default :
    explicitScript.allows (.opaque 1) .script .local = true := by
  decide

theorem explicit_manifest_after_default_denies :
    explicitManifestAfterDefault.allows (.opaque 1) .manifest .local = false := by
  decide

theorem explicit_manifest_before_default_denies :
    explicitManifestBeforeDefault.allows (.opaque 1) .manifest .local = false := by
  decide

theorem standard_csp_denies_manifest :
    standardCsp.allows (.opaque 1) .manifest .local = false := by
  decide

theorem standard_csp_denies_object :
    standardCsp.allows (.opaque 1) .object .local = false := by
  decide

theorem standard_csp_denies_base :
    standardCsp.allows (.opaque 1) .base .local = false := by
  decide

theorem standard_csp_denies_script_attributes :
    standardCsp.allows (.opaque 1) .scriptAttr .local = false := by
  decide

/-! A concrete empty-policy example keeps the allowlist obligation visible to readers. -/
def emptyPolicy : ConnectionPolicy := { grants := [] }

def exampleEndpoint : Endpoint :=
  { origin := .opaque 7, channel := "data" }

example : emptyPolicy.authorized exampleEndpoint = false := by
  apply no_grant_denies
  intro grant h
  exact nomatch h

end Silmaril.Semantics.WebTiles
