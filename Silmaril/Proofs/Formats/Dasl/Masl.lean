module

public import Silmaril.Formats.Dasl.Masl.Tile

@[expose] public section

namespace Silmaril.Proofs.Formats.Dasl.Masl

open Silmaril.Formats.Dasl.Masl

theorem effectiveHeader_spec {paths : List String} {self : Option String}
    {entry : String × Value} {header : Header}
    (h : effectiveHeader paths self entry = some header) :
    header.1 = entry.1 ∧ supportedHeaders.contains entry.1 = true ∧
      (targetHeaders.contains entry.1 = true →
        ∃ me, self = some me ∧ targetOK paths me header.2 = true) := by
  unfold effectiveHeader at h
  by_cases s : supportedHeaders.contains entry.1 = true
  · cases hs : string? entry.2 with
    | none => simp only [s, hs, ↓reduceIte, reduceCtorEq] at h
    | some text =>
      by_cases t : targetHeaders.contains entry.1 = true
      · cases self with
        | none => simp only [s, hs, t, ↓reduceIte, reduceCtorEq] at h
        | some me =>
          by_cases ok : targetOK paths me text = true
          · simp only [s, hs, t, ok, ↓reduceIte, Option.some.injEq] at h
            subst h; exact ⟨rfl, s, fun _ => ⟨me, rfl, ok⟩⟩
          · simp only [s, hs, t, ok, ↓reduceIte, reduceCtorEq] at h
      · simp only [s, hs, t, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h; exact ⟨rfl, s, fun t' => absurd t' t⟩
  · simp only [s, ↓reduceIte, reduceCtorEq] at h

theorem effectiveHeader_name {paths : List String} {self : Option String}
    {entry : String × Value} {header : Header}
    (h : effectiveHeader paths self entry = some header) :
    header.1 = entry.1 ∧ header.1 ∈ supportedHeaders := by
  obtain ⟨name, s, _⟩ := effectiveHeader_spec h
  exact ⟨name, by simpa [name] using s⟩

theorem effectiveHeader_target {paths : List String} {self : String}
    {entry : String × Value} {header : Header}
    (h : effectiveHeader paths (some self) entry = some header)
    (target : header.1 ∈ targetHeaders) : targetOK paths self header.2 = true := by
  obtain ⟨name, _, t⟩ := effectiveHeader_spec h
  obtain ⟨me, same, ok⟩ := t (by simpa [← name] using target)
  cases same; exact ok

theorem effectiveHeader_root {paths : List String} {entry : String × Value} {header : Header}
    (h : effectiveHeader paths none entry = some header) : header.1 ∉ targetHeaders := by
  obtain ⟨name, _, t⟩ := effectiveHeader_spec h
  intro target
  obtain ⟨_, same, _⟩ := t (by simpa [← name] using target)
  cases same

theorem effectiveResource_path {profile : Profile} {paths : List String}
    {entry : String × Value} {resource : EffectiveResource}
    (h : effectiveResource profile paths entry = some resource) : resource.path = entry.1 := by
  unfold effectiveResource at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h; rfl
  · cases h

theorem effectiveResource_target {profile : Profile} {paths : List String}
    {entry : String × Value} {resource : EffectiveResource} {header : Header}
    (h : effectiveResource profile paths entry = some resource) (mem : header ∈ resource.headers)
    (target : header.1 ∈ targetHeaders) : targetOK paths resource.path header.2 = true := by
  unfold effectiveResource at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h
        obtain ⟨field, _, hField⟩ := List.mem_filterMap.mp mem
        exact effectiveHeader_target hField target
  · cases h

theorem mapM_paths {profile : Profile} {paths : List String} :
    ∀ {entries : List (String × Value)} {resources : List EffectiveResource},
      entries.mapM (effectiveResource profile paths) = some resources →
        resources.map EffectiveResource.path = entries.map Prod.fst
  | [], resources, h => by simp at h; subst h; rfl
  | entry :: rest, resources, h => by
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨resource, hResource, tail, hTail, rfl⟩ := h
      simp [effectiveResource_path hResource, mapM_paths hTail]

theorem mapM_mem {profile : Profile} {paths : List String} :
    ∀ {entries : List (String × Value)} {resources : List EffectiveResource}
      {resource : EffectiveResource},
      entries.mapM (effectiveResource profile paths) = some resources → resource ∈ resources →
        ∃ entry, effectiveResource profile paths entry = some resource
  | [], resources, _, h, mem => by simp at h; subst h; cases mem
  | entry :: rest, resources, resource, h, mem => by
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨first, hFirst, tail, hTail, rfl⟩ := h
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨entry, hFirst⟩
      · exact mapM_mem hTail mem

/-- The shape of every successful consumer reading. -/
theorem effectiveWith_cases {profile : Profile} {value : Value} {model : Effective}
    (h : effectiveWith profile value = some model) :
    ∃ entries, objectEntries value = some entries ∧
      ((∃ resources rs, member entries "resources" = some resources ∧
          objectEntries resources = some rs ∧
          rs.mapM (effectiveResource profile (rs.map Prod.fst)) = some model.resources ∧
          model.mode = .bundle ∧ model.src = none ∧ model.headers = []) ∨
       (member entries "resources" = none ∧ model.mode ≠ .bundle ∧ model.resources = [] ∧
          (∀ header ∈ model.headers, header.1 ∉ targetHeaders))) := by
  unfold effectiveWith at h
  split at h
  · split at h
    · cases h
    · rename_i entries hEntries
      refine ⟨entries, hEntries, ?_⟩
      split at h
      · rename_i resources hResources
        split at h
        · cases h
        · rename_i rs hRs
          obtain ⟨list, hList, rfl⟩ := Option.map_eq_some_iff.mp h
          exact Or.inl ⟨resources, rs, hResources, hRs, hList, rfl, rfl, rfl⟩
      · rename_i hResources
        split at h
        · obtain ⟨cid, _, rfl⟩ := Option.map_eq_some_iff.mp h
          refine Or.inr ⟨hResources, by simp, rfl, ?_⟩
          intro header mem
          obtain ⟨field, _, hField⟩ := List.mem_filterMap.mp mem
          exact effectiveHeader_root hField
        · cases h
          exact Or.inr ⟨hResources, by simp, rfl, by simp⟩
  · cases h

theorem effectiveWith_bundle_src {profile : Profile} {value : Value} {model : Effective}
    (h : effectiveWith profile value = some model) (bundle : model.mode = .bundle) :
    model.src = none := by
  obtain ⟨_, _, ⟨_, _, _, _, _, _, src, _⟩ | ⟨_, notBundle, _, _⟩⟩ := effectiveWith_cases h
  · exact src
  · exact absurd bundle notBundle

theorem effectiveWith_resources_bundle {profile : Profile} {value : Value} {model : Effective}
    {entries : List (String × Value)} {resources : Value}
    (hEntries : objectEntries value = some entries)
    (hResources : member entries "resources" = some resources)
    (h : effectiveWith profile value = some model) : model.mode = .bundle := by
  obtain ⟨entries', hEntries', ⟨_, _, _, _, _, bundle, _⟩ | ⟨none, _, _, _⟩⟩ :=
    effectiveWith_cases h
  · exact bundle
  · rw [hEntries] at hEntries'; cases hEntries'
    rw [hResources] at none; cases none

theorem effectiveWith_paths {profile : Profile} {value : Value} {model : Effective}
    (h : effectiveWith profile value = some model) (bundle : model.mode = .bundle) :
    ∃ entries rs, objectEntries value = some entries ∧
      (member entries "resources").bind objectEntries = some rs ∧
      model.resources.map EffectiveResource.path = rs.map Prod.fst := by
  obtain ⟨entries, hE, ⟨_, rs, hR, hRs, hList, _⟩ | ⟨_, notBundle, _⟩⟩ := effectiveWith_cases h
  · exact ⟨entries, rs, hE, by simp [hR, hRs], mapM_paths hList⟩
  · exact absurd bundle notBundle

theorem effectiveWith_target {profile : Profile} {value : Value} {model : Effective}
    (h : effectiveWith profile value = some model) {resource : EffectiveResource}
    (mem : resource ∈ model.resources) {header : Header} (hMem : header ∈ resource.headers)
    (target : header.1 ∈ targetHeaders) :
    header.2 ≠ resource.path ∧ header.2 ∈ model.resources.map EffectiveResource.path := by
  obtain ⟨_, _, ⟨_, rs, _, _, hList, _, _, _⟩ | ⟨_, _, empty, _⟩⟩ := effectiveWith_cases h
  · obtain ⟨entry, hEntry⟩ := mapM_mem hList mem
    have ok := effectiveResource_target hEntry hMem target
    rw [← mapM_paths hList] at ok
    simp only [targetOK, Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem] at ok
    exact ⟨ok.1, ok.2⟩
  · rw [empty] at mem; cases mem

theorem link_jsonLink {value : Value} {cid : Cid} (h : link? value = some cid) :
    jsonLink? value = none := by
  cases value with
  | scalar leaf => simp [jsonLink?, objectEntries]
  | list _ => simp [link?] at h
  | map _ => simp [link?] at h

theorem atBlob_disjoint {value : Value} {blob : AtBlob} (h : atBlobCbor? value = some blob) :
    atBlobJson? value = none := by
  unfold atBlobCbor? atBlobJson? atBlobWith at *
  cases hE : objectEntries value with
  | none => simp [hE] at h
  | some entries =>
    cases hR : member entries "ref" with
    | none => simp [hE, hR] at h
    | some ref =>
      cases hL : link? ref with
      | none => simp [hE, hR, hL] at h
      | some cid => simp [hR, link_jsonLink hL]

theorem verifiedUpload_sound {cidOf : List UInt8 → Cid} {blob : AtBlob} {bytes : List UInt8}
    (h : verifiedUpload cidOf blob bytes = true) :
    cidOf bytes = blob.ref ∧ bytes.length = blob.size := by
  simpa [verifiedUpload, verifiedAcquisition, sizeMatches] using h

theorem tileWith_bundle {profile : Profile} {value : Value} {model : Effective}
    (h : tileWith? profile value = some model) :
    model.mode = .bundle ∧ model.src = none ∧ model.resources.any (·.path == "/") := by
  unfold tileWith? at h
  cases hE : objectEntries value with
  | none => simp [hE] at h
  | some entries =>
    cases hM : effectiveWith profile value with
    | none => simp [hE, hM] at h
    | some found =>
      simp only [hE, hM, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · cases h
      · split at h
        · rename_i ok
          cases h
          simp only [Bool.and_eq_true, beq_iff_eq] at ok
          exact ⟨ok.1, effectiveWith_bundle_src hM ok.1, ok.2⟩
        · cases h

end Silmaril.Proofs.Formats.Dasl.Masl
