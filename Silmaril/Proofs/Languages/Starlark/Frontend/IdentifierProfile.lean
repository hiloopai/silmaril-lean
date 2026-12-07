module

public import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
import all Silmaril.Languages.Starlark.Frontend.Lexer.Defs
import all Silmaril.Languages.Starlark.Frontend.Defs
import all Silmaril.Languages.Starlark.Frontend.Module.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Frontend

open Silmaril.Languages.Starlark
open Silmaril.Languages.Starlark.Frontend

/-- Every accepted result (not just the fact of acceptance) is retained. -/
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

private theorem keeps_nonreserved (name : String) (h : IdentifierProfile.reserves .legacy name = false) :
    IdentifierProfile.reserves .pinnedGo name = false := by
  simp only [IdentifierProfile.reserves, Bool.or_false]
  exact (Bool.or_eq_false_iff.mp h).1

theorem identifier_admitted (name : String) (h : isAsciiIdentifier name = true) :
    isAsciiIdentifierWith .pinnedGo name = true := by
  unfold isAsciiIdentifier isAsciiIdentifierWith at h
  unfold isAsciiIdentifierWith
  cases hn : name.toList with
  | nil => simp [hn] at h
  | cons first rest =>
    simp only [hn] at h ⊢
    cases hr : IdentifierProfile.reserves .legacy name with
    | false => simpa only [hr, keeps_nonreserved name hr] using h
    | true => simp [hr] at h

private theorem word_retains (s : Cursor) : Retains (word .legacy s) (word .pinnedGo s) := by
  unfold word
  generalize ht : s.take (fun c => nameStart c || c.isDigit) = token
  obtain ⟨name, next⟩ := token
  dsimp only
  cases h : IdentifierProfile.reserves .legacy name
  · rw [keeps_nonreserved name h]
    exact same _
  · intro value impossible
    cases impossible

private theorem scanToken_retains (fuel : Nat) (s : Cursor) (c : Char) :
    Retains (scanToken .legacy fuel s c) (scanToken .pinnedGo fuel s c) := by
  unfold scanToken
  dsimp only
  split <;> try exact same _
  split <;> try exact same _
  split <;> first | exact same _ | exact word_retains s

private theorem scan_retains (indentation : IndentationProfile) (fuel : Nat) (s : Cursor) (layout : Layout) :
    Retains (scan .legacy indentation fuel s layout) (scan .pinnedGo indentation fuel s layout) := by
  induction fuel generalizing s layout with
  | zero => exact same _
  | succ fuel ih =>
    simp only [scan]
    apply retained_bind (same _)
    rintro ⟨s, layout⟩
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
            · apply retained_bind (scanToken_retains _ _ _)
              rintro ⟨kind, next⟩
              apply retained_bind (same _)
              intro nextLayout
              apply ih

theorem lex_refines {source : String} {tokens : List Token} (accepted : lex source = .ok tokens) :
    lexWith .pinnedGo source = .ok tokens :=
  scan_retains .spaceOnly (source.toList.length + 1) ⟨source.toList, {}⟩ {} tokens accepted

theorem lexUtf8_refines {source : ByteArray} {tokens : List Token} (accepted : lexUtf8 source = .ok tokens) :
    lexUtf8With .pinnedGo source = .ok tokens := by
  cases hs : String.fromUTF8? source with
  | none => simp [lexUtf8, lexUtf8With, lexUtf8WithIndentation, hs] at accepted
  | some text =>
    simp only [lexUtf8, lexUtf8With, lexUtf8WithIndentation, hs] at accepted ⊢
    exact lex_refines (source := text) accepted

private theorem loadExport_retains (s : Stream) :
    Retains (parseLoadExport .legacy s) (parseLoadExport .pinnedGo s) := by
  unfold parseLoadExport
  apply retained_bind (same _)
  rintro ⟨name, rest⟩
  dsimp only
  split
  · exact same _
  · cases h : isAsciiIdentifierWith .legacy name.text
    · intro _ impossible
      cases impossible
    · rw [identifier_admitted name.text h]
      exact same _

private theorem loadImport_retains (s : Stream) :
    Retains (parseLoadImport .legacy s) (parseLoadImport .pinnedGo s) := by
  unfold parseLoadImport
  split
  · apply retained_bind (same _)
    intro next
    exact retained_bind (loadExport_retains next) (fun _ => same _)
  · exact same _
  · exact retained_bind (loadExport_retains s) (fun _ => same _)

private theorem display_retains {α : Type} {left right : Stream → Except Diagnostic (α × Stream)}
    (each : ∀ s, Retains (left s) (right s)) (closing : String) (fuel : Nat) (s : Stream) (items : List α) :
    Retains (parseDisplayItems left closing fuel s items) (parseDisplayItems right closing fuel s items) := by
  induction fuel generalizing s items with
  | zero => exact same _
  | succ fuel ih =>
    simp only [parseDisplayItems]
    split
    · exact same _
    · apply retained_bind (each s)
      rintro ⟨value, rest⟩
      dsimp only
      split
      · apply ih
      · exact same _

private theorem load_retains (fuel : Nat) (s : Stream) :
    Retains (parseLoad .legacy fuel s) (parseLoad .pinnedGo fuel s) := by
  unfold parseLoad
  apply retained_bind (same _)
  intro inside
  apply retained_bind (same _)
  rintro ⟨label, rest⟩
  dsimp only
  split
  · exact same _
  · apply retained_bind (same _)
    intro next
    split
    · exact same _
    · exact retained_bind (display_retains loadImport_retains _ _ _ _) (fun _ => same _)

private theorem fileCommands_retains (exprFuel fuel : Nat) (lineStart leading : Bool) (s : Stream)
    (commands : List LocatedFileCommand) :
    Retains (parseFileCommands .legacy exprFuel fuel lineStart leading s commands)
      (parseFileCommands .pinnedGo exprFuel fuel lineStart leading s commands) := by
  induction fuel generalizing lineStart leading s commands with
  | zero => exact same _
  | succ fuel ih =>
    simp only [parseFileCommands]
    split
    · exact same _
    · apply ih
    · split
      · exact retained_bind (same _) (fun _ => ih _ _ _ _)
      · exact same _
    · exact same _
    · exact same _
    · apply retained_bind
      · split
        · split
          · exact load_retains exprFuel s
          · exact same _
        · exact same _
      · intro pair
        exact retained_bind (same _) (fun _ => ih _ _ _ _)

theorem parseFileUtf8_refines {bytes : ByteArray} {commands : List LocatedFileCommand}
    (accepted : parseFileUtf8 bytes = .ok commands) : parseFileUtf8With .pinnedGo bytes = .ok commands :=
  retained_bind (fun _ => lexUtf8_refines) (fun tokens =>
    fileCommands_retains (parserFuel tokens) (parserFuel tokens) true true { remaining := tokens } []) _ accepted

theorem parseUtf8_refines {bytes : ByteArray} {parsed : Module.ParsedModule}
    (accepted : Module.parseUtf8 bytes = .ok parsed) : Module.parseUtf8With .pinnedGo bytes = .ok parsed :=
  retained_bind (fun _ => parseFileUtf8_refines) (fun _ => same _) _ accepted

theorem runUtf8_refines {bytes : ByteArray} {parsed : Module.ParsedModule}
    (accepted : Module.parseUtf8 bytes = .ok parsed) (profile : Functions.Lowering.Resolve.Profile) :
    Module.runUtf8With .pinnedGo bytes profile = Module.runUtf8 bytes profile := by
  rw [Module.runUtf8, Module.runUtf8With, Module.runUtf8With, parseUtf8_refines accepted]
  have old : Module.parseUtf8With .legacy bytes = .ok parsed := accepted
  rw [old]

end Silmaril.Proofs.Languages.Starlark.Frontend
