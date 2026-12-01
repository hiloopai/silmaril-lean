module

public import Silmaril.Formats.Email.Mime.Entity.Multipart

@[expose] public section

namespace Silmaril.Proofs.Formats.Email.Mime.Entity

open Silmaril.Formats.Email.Mime.Entity
open Silmaril.Formats.Email.Mime.Transfer
open splitMultipart?

variable {dash : Octets} {pre epi : Option Octets} {done cur lines parts : List Octets} {s : Split}

private theorem collect_data (xs : List Octets) (h : DataLines dash xs) :
    collect dash pre done cur (xs ++ lines) = collect dash pre done (xs.reverse ++ cur) lines := by
  induction xs generalizing cur with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht : DataLines dash xs := fun l hl => h l (by simp [hl])
    simp only [List.cons_append, collect, ha, List.reverse_cons, List.append_assoc]
    exact ih ht

private theorem collect_complete (h : PartSequence dash lines parts epi) (preamble : Option Octets)
    (prev : List Octets) :
    collect dash preamble prev [] lines = some ⟨preamble, prev.reverse ++ parts, epi⟩ := by
  induction h generalizing prev with
  | @last part close rest epi ne data cm post =>
    rw [collect_data part data]
    simp [collect, cm, ne, post, List.reverse_cons]
  | @more part openLine rest parts epi ne data om tail ih =>
    rw [collect_data part data]
    simp [collect, om, ne, ih, List.reverse_cons, List.append_assoc]

private theorem collect_sound (hcur : DataLines dash cur)
    (h : collect dash pre done cur lines = some s) :
    ∃ ps, s.preamble = pre ∧ s.parts = done.reverse ++ ps ∧
      PartSequence dash (cur.reverse ++ lines) ps s.epilogue := by
  induction lines generalizing cur done with
  | nil => simp [collect] at h
  | cons line rest ih =>
    have revData : DataLines dash cur.reverse := fun l hl => hcur l (by simpa using hl)
    cases hm : marker dash line with
    | data =>
      have hc : DataLines dash (line :: cur) := by
        intro l hl
        rcases List.mem_cons.mp hl with rfl | hl
        · exact hm
        · exact hcur _ hl
      simpa [List.reverse_cons, List.append_assoc] using
        ih hc (by simpa [collect, hm] using h)
    | collision => simp [collect, hm] at h
    | close =>
      cases cur with
      | nil => simp [collect, hm] at h
      | cons a cs =>
        cases hp : discard? rest with
        | none => simp [collect, hm, hp] at h
        | some post =>
          simp [collect, hm, hp] at h
          subst s
          exact ⟨_, rfl, by simp [List.reverse_cons], .last (by simp) revData hm hp⟩
    | openPart =>
      cases cur with
      | nil => simp [collect, hm] at h
      | cons a cs =>
        obtain ⟨ps, hpre, hps, tail⟩ := ih (cur := []) (by simp [DataLines])
          (by simpa [collect, hm] using h)
        exact ⟨_, hpre, by simpa [List.reverse_cons, List.append_assoc] using hps,
          .more (by simp) revData hm (by simpa using tail)⟩

private theorem seek_data (xs : List Octets) (h : DataLines dash xs) :
    seek dash cur (xs ++ lines) = seek dash (xs.reverse ++ cur) lines := by
  induction xs generalizing cur with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht : DataLines dash xs := fun l hl => h l (by simp [hl])
    simp only [List.cons_append, seek, ha, List.reverse_cons, List.append_assoc]
    exact ih ht

private theorem seek_sound (hcur : DataLines dash cur) (h : seek dash cur lines = some s) :
    ∃ pre first rest, cur.reverse ++ lines = pre ++ first :: rest ∧ DataLines dash pre ∧
      discard? pre = some s.preamble ∧ marker dash first = .openPart ∧ PartSequence dash rest s.parts s.epilogue := by
  induction lines generalizing cur with
  | nil => simp [seek] at h
  | cons line rest ih =>
    cases hm : marker dash line with
    | data =>
      have hc : DataLines dash (line :: cur) := by
        intro l hl
        rcases List.mem_cons.mp hl with rfl | hl
        · exact hm
        · exact hcur _ hl
      simpa [List.reverse_cons, List.append_assoc] using ih hc (by simpa [seek, hm] using h)
    | collision | close => simp [seek, hm] at h
    | openPart =>
      cases hp : discard? cur.reverse with
      | none => simp [seek, hm, hp] at h
      | some pre =>
        have hc : collect dash pre [] [] rest = some s := by simpa [seek, hm, hp] using h
        obtain ⟨_, hpre, hps, ht⟩ := collect_sound (by simp [DataLines]) hc
        exact ⟨cur.reverse, line, rest, rfl, fun l hl => hcur l (by simpa using hl),
          hpre ▸ hp, hm, by simpa [hps] using ht⟩

theorem split_exact {boundary : String} {wire : Octets} {s : Split} :
    splitMultipart? boundary wire = some s ↔ MultipartSyntax boundary wire s := by
  unfold MultipartSyntax splitMultipart?
  dsimp only
  constructor
  · intro h
    cases hv : validBoundary boundary with
    | false => simp [hv] at h
    | true =>
      refine ⟨rfl, ?_⟩
      simpa using seek_sound (cur := []) (by simp [DataLines]) (by simpa [hv] using h)
  · rintro ⟨hv, pre, first, rest, eq, data, hp, hm, tail⟩
    simp only [hv, guard, pure, bind, Option.bind, eq, seek_data pre data, List.append_nil]
    simp only [seek, hm, List.reverse_reverse, hp]
    exact collect_complete tail s.preamble []

end Silmaril.Proofs.Formats.Email.Mime.Entity
