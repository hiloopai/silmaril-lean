module

public import Silmaril.Formats.Atproto.Identifier.Defs

@[expose] public section

namespace Silmaril.Proofs.Formats.Atproto.Identifier

open Silmaril.Formats.Atproto

theorem not_mem_of_all {p : Char → Bool} {s : List Char} {c : Char} (all : s.all p = true)
    (excluded : p c = false) : c ∉ s := by
  intro mem
  have := List.all_eq_true.mp all c mem
  simp_all

theorem handle_all {s : List Char} (valid : Handle.valid s = true) : s.all isHostChar = true := by
  simp only [Handle.valid, Bool.and_eq_true] at valid
  exact valid.1.2

theorem did_all {s : List Char} (valid : Did.valid s = true) : s.all isDidChar = true := by
  simp only [Did.valid, Bool.and_eq_true] at valid
  exact valid.1.2

theorem nsid_all {s : List Char} (valid : Nsid.valid s = true) : s.all isHostChar = true := by
  simp only [Nsid.valid, Bool.and_eq_true] at valid
  exact valid.1.2

theorem recordKey_all {s : List Char} (valid : RecordKey.valid s = true) :
    s.all isRecordKeyChar = true := by
  simp only [RecordKey.valid, Bool.and_eq_true] at valid
  exact valid.1.1.2

theorem split_prefix {s : List Char} {parts : List Char × List Char} (split : Did.split? s = some parts) :
    ∃ rest, s = 'd' :: 'i' :: 'd' :: ':' :: rest := by
  unfold Did.split? at split
  split at split <;> simp_all

theorem did_prefix {s : List Char} (valid : Did.valid s = true) :
    ∃ rest, s = 'd' :: 'i' :: 'd' :: ':' :: rest := by
  simp only [Did.valid, Bool.and_eq_true] at valid
  obtain ⟨_, matched⟩ := valid
  cases split : Did.split? s with
  | none => simp [split] at matched
  | some parts => exact split_prefix split

theorem handle_not_did {s : List Char} (handle : Handle.valid s = true) : Did.valid s = false := by
  cases did : Did.valid s
  · rfl
  · obtain ⟨rest, rfl⟩ := did_prefix did
    exact absurd (by simp) (not_mem_of_all (handle_all handle) (c := ':') (by decide))

theorem parse_render (identifier : AtIdentifier) :
    AtIdentifier.parse? identifier.render = some identifier := by
  cases identifier with
  | did value => simp [AtIdentifier.parse?, AtIdentifier.render, value.property]
  | handle value =>
    simp [AtIdentifier.parse?, AtIdentifier.render, value.property, handle_not_did value.property]

theorem render_of_parse {s : String} {identifier : AtIdentifier}
    (parsed : AtIdentifier.parse? s = some identifier) : identifier.render = s := by
  unfold AtIdentifier.parse? at parsed
  split at parsed
  · cases parsed; rfl
  · split at parsed
    · cases parsed; rfl
    · cases parsed

theorem no_slash_render (identifier : AtIdentifier) : '/' ∉ identifier.render.toList := by
  cases identifier with
  | did value => exact not_mem_of_all (did_all value.property) (by decide)
  | handle value => exact not_mem_of_all (handle_all value.property) (by decide)

theorem no_slash_segments (path : AtUri.Path) : ∀ segment ∈ path.segments, '/' ∉ segment.toList := by
  cases path with
  | repo => simp [AtUri.Path.segments]
  | collection nsid =>
    simpa [AtUri.Path.segments] using not_mem_of_all (nsid_all nsid.property) (by decide)
  | record nsid rkey =>
    simp only [AtUri.Path.segments, List.mem_cons, List.not_mem_nil, or_false]
    rintro segment (rfl | rfl)
    · exact not_mem_of_all (nsid_all nsid.property) (by decide)
    · exact not_mem_of_all (recordKey_all rkey.property) (by decide)

theorem path_parse_segments (path : AtUri.Path) :
    AtUri.Path.parse? (path.segments.map String.toList) = some path := by
  cases path with
  | repo => rfl
  | collection nsid => simp [AtUri.Path.segments, AtUri.Path.parse?, nsid.property]
  | record nsid rkey =>
    simp [AtUri.Path.segments, AtUri.Path.parse?, nsid.property, rkey.property]

theorem path_segments_of_parse {segments : List (List Char)} {path : AtUri.Path}
    (parsed : AtUri.Path.parse? segments = some path) : path.segments.map String.toList = segments := by
  unfold AtUri.Path.parse? at parsed
  split at parsed
  · cases parsed; rfl
  · split at parsed
    · cases parsed; simp [AtUri.Path.segments]
    · cases parsed
  · split at parsed
    · split at parsed
      · cases parsed; simp [AtUri.Path.segments]
      · cases parsed
    · cases parsed
  · cases parsed

theorem body_splitOn (uri : AtUri) :
    uri.body.splitOn '/' = (uri.authority.render :: uri.path.segments).map String.toList := by
  unfold AtUri.body
  apply List.splitOn_intercalate
  · simp only [List.map_cons, List.mem_cons, List.mem_map]
    rintro segment (rfl | ⟨text, mem, rfl⟩)
    · exact no_slash_render uri.authority
    · exact no_slash_segments uri.path text mem
  · simp

theorem atUri_parse_render (uri : AtUri) : AtUri.parse? uri.render = some uri := by
  have split := body_splitOn uri
  simp only [AtUri.parse?, AtUri.render, String.toList_ofList]
  simp only [List.map_cons] at split
  rw [show "at://".toList = ['a', 't', ':', '/', '/'] from rfl]
  simp only [List.cons_append, List.nil_append, split, String.ofList_toList, parse_render,
    path_parse_segments]
  rfl

theorem atUri_render_of_parse {s : String} {uri : AtUri} (parsed : AtUri.parse? s = some uri) :
    uri.render = s := by
  unfold AtUri.parse? at parsed
  split at parsed
  · rename_i body shape
    split at parsed
    · rename_i authority path split
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at parsed
      obtain ⟨identifier, readAuthority, p, readPath, rfl⟩ := parsed
      have rendered := render_of_parse readAuthority
      have segments := path_segments_of_parse readPath
      apply String.toList_inj.mp
      have whole := List.intercalate_splitOn (xs := body) '/'
      rw [split] at whole
      simp only [AtUri.render, AtUri.body, String.toList_ofList, shape, List.map_cons, rendered,
        String.toList_ofList, segments, whole]
      rfl
    · cases parsed
  · cases parsed

end Silmaril.Proofs.Formats.Atproto.Identifier
