module

public import Silmaril.Formats.Dasl.Masl.Defs
import Silmaril.Proofs.Formats.Dasl.Masl

@[expose] public section

namespace Silmaril.Formats.Dasl.Masl

/-! ## Strict authoring -/

theorem invalid_non_object : validate (.scalar (.data .null) : Value) = false := by
  rfl

theorem valid_single (cid : Cid) :
    validate (.map (.objCons "src" (.scalar (.link cid)) (.objNil)) : Value) = true := by
  simp [validate, validateWith, validateEntriesWith, objectEntries, members, member, drisl,
    link?, wellFormed?, distinct, headerTypes, supportedHeaders, targetHeaders]

theorem invalid_relative_resource :
    validate (.map (.objCons "resources"
      (.map (.objCons "relative" (.map (.objNil)) (.objNil))) (.objNil)) : Value) = false := by
  decide +kernel

/-! ## Consumer semantics -/

/-- Effective headers are listed MASL headers in their lowercase spelling, so
other casings and `content-encoding` are never effective. -/
theorem effectiveHeader_supported {paths : List String} {self : Option String}
    {entry : String × Value} {header : Header}
    (h : effectiveHeader paths self entry = some header) :
    header.1 = entry.1 ∧ header.1 ∈ supportedHeaders :=
  Proofs.Formats.Dasl.Masl.effectiveHeader_name h

/-- In Bundle Mode the effective `src` is absent, whatever the document wrote. -/
theorem effectiveWith_bundle_src {profile : Profile} {value : Value} {model : Effective}
    (h : effectiveWith profile value = some model) (bundle : model.mode = .bundle) :
    model.src = none :=
  Proofs.Formats.Dasl.Masl.effectiveWith_bundle_src h bundle

/-- A present `resources` member selects Bundle Mode, even beside `src`. -/
theorem effectiveWith_resources_bundle {profile : Profile} {value : Value} {model : Effective}
    {entries : List (String × Value)} {resources : Value}
    (hEntries : objectEntries value = some entries)
    (hResources : member entries "resources" = some resources)
    (h : effectiveWith profile value = some model) : model.mode = .bundle :=
  Proofs.Formats.Dasl.Masl.effectiveWith_resources_bundle hEntries hResources h

/-- An effective `sourcemap` or `speculation-rules` names another resource of
the same effective bundle. -/
theorem effectiveWith_target {profile : Profile} {value : Value} {model : Effective}
    (h : effectiveWith profile value = some model) {resource : EffectiveResource}
    (mem : resource ∈ model.resources) {header : Header} (hMem : header ∈ resource.headers)
    (target : header.1 ∈ targetHeaders) :
    header.2 ≠ resource.path ∧ header.2 ∈ model.resources.map EffectiveResource.path :=
  Proofs.Formats.Dasl.Masl.effectiveWith_target h mem hMem target

/-- Effective resource paths are exactly the keys of the `resources` map. -/
theorem effectiveWith_paths {profile : Profile} {value : Value} {model : Effective}
    (h : effectiveWith profile value = some model) (bundle : model.mode = .bundle) :
    ∃ entries rs, objectEntries value = some entries ∧
      (member entries "resources").bind objectEntries = some rs ∧
      model.resources.map EffectiveResource.path = rs.map Prod.fst :=
  Proofs.Formats.Dasl.Masl.effectiveWith_paths h bundle

theorem effective_bundle_src {value : Value} {model : Effective}
    (h : effective? value = some model) (bundle : model.mode = .bundle) : model.src = none :=
  effectiveWith_bundle_src h bundle

end Silmaril.Formats.Dasl.Masl
