module

meta import Lean.Elab.Tactic.Cbv
import all Silmaril.Languages.Rust.Grammar.LocalBlock.LegacyReplay.Thms
import all Silmaril.Proofs.Languages.Rust.Grammar.LocalBlock.LegacyReplay
import all Silmaril.Languages.Rust.Grammar.LocalBlock.Defs
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.Items
import all Silmaril.Languages.Rust.Grammar.Attribute
import all Silmaril.Languages.Rust.Grammar.ItemSequence
import all Silmaril.Languages.Rust.Grammar.Visibility.Defs
import all Silmaril.Languages.Rust.Grammar.SimplePath

namespace Silmaril.Languages.Rust.Grammar.Parser

private def emptySemi : TokenTree := .leaf ⟨1, 2⟩ (.punct ';' .alone)
private def unitGroup : TokenTree := .group .paren ⟨3, 4⟩ ⟨4, 5⟩ []

example : LegacyEntryKeepsEOF 8 6 [emptySemi, unitGroup] := by cbv

private theorem semiStep : LocalEntrySyntax 8 6 [emptySemi, unitGroup]
    (.inr (.legacy (.empty ⟨1, 2⟩), [unitGroup])) := by
  refine LocalEntrySyntax.legacy (LocalDispatchPrefix.ordinary (dec := ⟨[], none⟩)
    (input := [emptySemi, unitGroup]) (by cbv) (by cbv) ?_) ?_
  · intro h
    unfold LocalMacroHead at h
    obtain ⟨_, _, h, _⟩ := h
    cbv at h
    contradiction
  · cbv

example : ordinaryLegacyContents 9 6 [emptySemi, unitGroup] = .ok ([.empty ⟨1, 2⟩], some (.unit ⟨3, 5⟩)) :=
  (localLegacyStatement_replay_iff (by cbv) semiStep).mpr (by cbv)

-- A successful step with zero remaining fuel does not guarantee a successful suffix replay.
example : legacyBlockEntryPrefix 0 6 [emptySemi] = .ok (.inr (.empty ⟨1, 2⟩, [])) := by cbv
example : ordinaryLegacyContents 1 6 [emptySemi] =
    .error ⟨.parse, .unsupported, ⟨6, 6⟩, none, "parser recursion budget exhausted"⟩ := by cbv
example : ordinaryLegacyContents 2 6 [emptySemi] = .ok ([.empty ⟨1, 2⟩], none) := by cbv

example : ordinaryLegacyContents 1 6 [] = .ok ([], none) := by
  apply localLegacyTail_replay (by cbv)
  refine .tail (.ordinary (dec := ⟨[], none⟩) (input := []) (by cbv) (by cbv) ?_) (by cbv)
  rintro ⟨path, rest, h, _⟩
  cbv at h
  contradiction

private def localLet : List TokenTree :=
  [.leaf ⟨1, 4⟩ (.word "let"), .leaf ⟨5, 6⟩ (.word "x"), .leaf ⟨7, 8⟩ (.punct '=' .alone),
    .group .paren ⟨9, 10⟩ ⟨10, 11⟩ [], .leaf ⟨11, 12⟩ (.punct ';' .alone),
    .group .paren ⟨13, 14⟩ ⟨14, 15⟩ []]

example : LegacyEntryKeepsEOF 16 16 localLet := by
  cbv
  intro stmt next h
  cases h
  rfl

example : legacyBlockEntryPrefix 16 16 localLet = .ok (.inr
    (.letBind ⟨1, 12⟩ ⟨⟨5, 6⟩, ⟨⟨5, 6⟩, "x", false⟩, .immutable⟩ none (.unit ⟨9, 11⟩),
      [.group .paren ⟨13, 14⟩ ⟨14, 15⟩ []])) := by cbv

private def finalUnit : TokenTree := .group .paren ⟨7, 8⟩ ⟨8, 9⟩ []
private def exprSemi : List TokenTree := [unitGroup, .leaf ⟨5, 6⟩ (.punct ';' .alone), finalUnit]

example : LegacyEntryKeepsEOF 8 10 exprSemi := by
  cbv
  intro expr next _ h _
  cases h
  rfl

example : legacyBlockEntryPrefix 8 10 exprSemi = .ok (.inr (.exprSemi ⟨3, 6⟩ (.unit ⟨3, 5⟩), [finalUnit])) := by cbv

-- `struct` uses the selected declaration branch, not a legacy derivation.
private def declaration : List TokenTree :=
  [.leaf ⟨1, 7⟩ (.word "struct"), .leaf ⟨8, 9⟩ (.word "S"), .leaf ⟨9, 10⟩ (.punct ';' .alone)]
example : selectLocalDispatch 11 declaration = .declaration := by cbv
example : (ordinaryLegacyContents 20 11 declaration).isOk = false := by cbv

#print axioms localLegacyStatement_replay_iff
#print axioms localLegacyTail_replay

end Silmaril.Languages.Rust.Grammar.Parser
