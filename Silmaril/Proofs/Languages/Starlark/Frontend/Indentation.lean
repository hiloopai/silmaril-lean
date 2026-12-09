module

public import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
import all Silmaril.Languages.Starlark.Frontend.Lexer.Defs
import all Silmaril.Languages.Starlark.Frontend.Lexer.Indentation.Defs
import all Silmaril.Languages.Starlark.Frontend.Defs
import all Silmaril.Languages.Starlark.Frontend.Module.Defs
import all Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Frontend.Indentation

open Silmaril.Languages.Starlark.Frontend
open Silmaril.Languages.Starlark.Frontend.Indentation

private theorem width_of_counts {raw : Nat} {chars : List Char} {n : Nat} (h : CountsFrom raw chars n)
    (acc : Nat) : goWidthFrom raw acc chars = acc + n := by
  induction h generalizing acc with
  | empty => simp [goWidthFrom]
  | space _ ih => simp [goWidthFrom, ih, Nat.add_assoc]
  | tab _ ih => simp [goWidthFrom, ih, Nat.add_assoc]

private theorem some_count (raw : Nat) (chars : List Char)
    (valid : ∀ c ∈ chars, c = ' ' ∨ c = '\t') : ∃ n, CountsFrom raw chars n := by
  induction chars generalizing raw with
  | nil => exact ⟨0, .empty raw⟩
  | cons c cs ih =>
    obtain ⟨tail, counted⟩ := ih (raw + 1) (fun k hk => valid k (by simp [hk]))
    rcases valid c List.mem_cons_self with h | h
    · subst c; exact ⟨1 + tail, .space counted⟩
    · subst c; exact ⟨8 - raw % 8 + tail, .tab counted⟩

theorem counts_iff (raw : Nat) (chars : List Char) (n : Nat)
    (valid : ∀ c ∈ chars, c = ' ' ∨ c = '\t') : CountsFrom raw chars n ↔ goWidthFrom raw 0 chars = n := by
  constructor
  · intro h
    simpa using width_of_counts h 0
  · intro h
    obtain ⟨m, hm⟩ := some_count raw chars valid
    have eq : goWidthFrom raw 0 chars = m := by simpa using width_of_counts hm 0
    exact (eq.symm.trans h) ▸ hm

private theorem plain_width (raw acc : Nat) (chars : List Char) (noTab : '\t' ∉ chars) :
    goWidthFrom raw acc chars = acc + chars.length := by
  induction chars generalizing raw acc with
  | nil => simp [goWidthFrom]
  | cons c cs ih =>
    have hne : c ≠ '\t' := fun eq => noTab (eq ▸ List.mem_cons_self)
    have tail : '\t' ∉ cs := fun h => noTab (List.mem_cons_of_mem c h)
    simp [goWidthFrom, hne, ih _ _ tail, Nat.add_assoc, Nat.add_comm 1]

theorem width_retains {chars : List Char} {n : Nat} (accepted : width .spaceOnly chars = some n) :
    width .pinnedGo chars = some n := by
  by_cases h : '\t' ∈ chars
  · simp [width, h] at accepted
  · simp [width, h] at accepted
    simpa [width, plain_width _ _ _ h] using accepted

private def Retains {ε α : Type} (old new : Except ε α) : Prop :=
  ∀ value, old = .ok value → new = .ok value

private theorem same {ε α : Type} (result : Except ε α) : Retains result result := fun _ h => h

private theorem retained_bind {ε α β : Type} {old new : Except ε α}
    {f g : α → Except ε β} (entry : Retains old new) (rest : ∀ a, Retains (f a) (g a)) :
    Retains (old >>= f) (new >>= g) := by
  intro value h
  cases ho : old with
  | error err => simp [ho, bind, Except.bind] at h
  | ok a => simpa [entry a ho, bind, Except.bind] using rest a value (by simpa [ho, bind, Except.bind] using h)

private theorem start_retains (s : Cursor) (layout : Layout) :
    Retains (startLine .spaceOnly s layout) (startLine .pinnedGo s layout) := by
  unfold startLine
  generalize hprefix : s.take isSpace = pair
  obtain ⟨spaces, next⟩ := pair
  dsimp only
  split
  · cases h : width .spaceOnly spaces.toList with
    | none => intro _ impossible; cases impossible
    | some n => rw [width_retains h]; exact same _
  · exact same _

private theorem scan_retains (identifiers : IdentifierProfile) (fuel : Nat) (s : Cursor) (layout : Layout) :
    Retains (scan identifiers .spaceOnly fuel s layout) (scan identifiers .pinnedGo fuel s layout) := by
  induction fuel generalizing s layout with
  | zero => exact same _
  | succ fuel ih =>
    simp only [scan]
    apply retained_bind
    · split
      · exact start_retains s layout
      · exact same _
    · rintro ⟨s, layout⟩
      dsimp only
      split
      · exact same _
      · split
        · split <;> apply ih
        · split
          · apply ih
          · split
            · apply ih
            · split
              · apply ih
              · apply retained_bind (same _)
                rintro ⟨kind, next⟩
                exact retained_bind (same _) (fun _ => ih _ _)

theorem lex_retains {identifiers : IdentifierProfile} {source : String} {tokens : List Token}
    (accepted : lexWith identifiers source = .ok tokens) :
    lexWithIndentation identifiers .pinnedGo source = .ok tokens :=
  scan_retains identifiers (source.toList.length + 1) ⟨source.toList, {}⟩ {} tokens accepted

theorem lexUtf8_retains {identifiers : IdentifierProfile} {bytes : ByteArray} {tokens : List Token}
    (accepted : lexUtf8With identifiers bytes = .ok tokens) :
    lexUtf8WithIndentation identifiers .pinnedGo bytes = .ok tokens := by
  cases read : String.fromUTF8? bytes with
  | none => simp [lexUtf8With, lexUtf8WithIndentation, read] at accepted
  | some text =>
    simp only [lexUtf8With, lexUtf8WithIndentation, read] at accepted ⊢
    exact lex_retains (source := text) accepted

theorem parseFile_retains {identifiers : IdentifierProfile} {fields : Bool} {bytes : ByteArray}
    {commands : List LocatedFileCommand}
    (accepted : parseFileUtf8WithProfile ⟨identifiers, .spaceOnly, fields⟩ bytes = .ok commands) :
    parseFileUtf8WithProfile ⟨identifiers, .pinnedGo, fields⟩ bytes = .ok commands := by
  unfold parseFileUtf8WithProfile at accepted ⊢
  exact retained_bind (fun _ => lexUtf8_retains) (fun _ => same _) commands accepted

theorem spaceOnly_eq (identifiers : IdentifierProfile) (fields : Bool) (bytes : ByteArray) :
    Module.parseUtf8WithProfile ⟨identifiers, .spaceOnly, fields⟩ bytes =
      if fields then Module.parseUtf8WithFields identifiers bytes else Module.parseUtf8With identifiers bytes := by
  cases fields <;> rfl

theorem parse_retains {identifiers : IdentifierProfile} {fields : Bool} {bytes : ByteArray}
    {parsed : Module.ParsedModule}
    (accepted : Module.parseUtf8WithProfile ⟨identifiers, .spaceOnly, fields⟩ bytes = .ok parsed) :
    Module.parseUtf8WithProfile ⟨identifiers, .pinnedGo, fields⟩ bytes = .ok parsed :=
  retained_bind (fun _ => parseFile_retains) (fun _ => same _) parsed accepted

theorem run_retains {identifiers : IdentifierProfile} {fields : Bool} {bytes : ByteArray}
    {parsed : Module.ParsedModule}
    (accepted : Module.parseUtf8WithProfile ⟨identifiers, .spaceOnly, fields⟩ bytes = .ok parsed)
    (resolve : Silmaril.Languages.Starlark.Functions.Lowering.Resolve.Profile) :
    Module.runUtf8WithProfile ⟨identifiers, .pinnedGo, fields⟩ bytes resolve =
      Module.runUtf8WithProfile ⟨identifiers, .spaceOnly, fields⟩ bytes resolve := by
  rw [Module.runUtf8WithProfile, Module.runUtf8WithProfile, parse_retains accepted, accepted]

private theorem retained_mapError {ε ε' α : Type} (f : ε → ε') {old new : Except ε α}
    (h : Retains old new) : Retains (old.mapError f) (new.mapError f) := by
  intro value ok
  cases ho : old with
  | error error => simp [ho, Except.mapError] at ok
  | ok a =>
    simp only [ho, Except.mapError, Except.ok.injEq] at ok
    simp [h a ho, Except.mapError, ok]

theorem prepare_retains {identifiers : IdentifierProfile} {fields : Bool} {sources : Array Module.Loader.TextEntry}
    {prepared : Module.Loader.Prepared}
    (accepted : Module.Loader.prepareWithProfile ⟨identifiers, .spaceOnly, fields⟩ sources = .ok prepared) :
    Module.Loader.prepareWithProfile ⟨identifiers, .pinnedGo, fields⟩ sources = .ok prepared := by
  simp only [Module.Loader.prepareWithProfile, Module.Loader.prepareUsing, ← Array.foldlM_toList] at accepted ⊢
  revert accepted
  generalize sources.toList = entries
  revert prepared
  generalize hstart : ({} : Module.Loader.Prepared) = initial
  clear hstart
  induction entries generalizing initial with
  | nil => exact fun h => h
  | cons entry entries ih =>
    simp only [List.foldlM_cons]
    apply retained_bind
    · apply retained_bind (retained_mapError _ (fun _ => parse_retains))
      intro parsed
      exact same _
    · exact fun next value h => ih next (prepared := value) h

end Silmaril.Proofs.Languages.Starlark.Frontend.Indentation
