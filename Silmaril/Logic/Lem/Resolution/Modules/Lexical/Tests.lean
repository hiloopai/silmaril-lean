module

import Silmaril.Logic.Lem.Resolution.Modules.Lexical.Thms
meta import Silmaril.Logic.Lem.Resolution.Modules.Lexical.Defs
import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs
import all Silmaril.Logic.Lem.Shallow.Notation

/-! # Private opens and explicit re-exports of named source -/

namespace Silmaril.Logic.Lem.Elaboration.Lexical.Tests
open scoped Shallow

private def parsed := lem_files% ["view.lem" => "open import Base let copy = secret"]
private def view := parsed.val[0]'(by decide)

private def base := Namespace.mk ["Base"] [("secret", ["Base", "secret"])] []
private def left := Namespace.mk [] [] [("Base", base)]
private def right := Namespace.mk [] [("secret", ["Hidden", "secret"])]
  [("Hidden", .mk ["Hidden"] [] []), ("Base", base)]
private def entries := [Namespace.mk [] [("copy", ["View", "copy"])] []]

private theorem meaning : Block Ordinary ["View"] left view.decls entries [["Base"]] := by
  apply Block.modules (ms := [base]) (rs := []) (es := entries)
  · exact .cons (.child rfl (.here _)) .nil
  exact .binding rfl (.value (x := ⟨_, "copy"⟩) rfl) .done

private theorem visible : ImportsAgree ["View"] view.decls left right := by
  intro k d site p hp
  cases site with
  | head => cases List.mem_singleton.mp hp; rfl
  | tail later => cases later with
    | head => cases hp
    | tail bad => cases bad

example : left ≠ right := by intro h; cases congrArg Namespace.values h

example : Block Ordinary ["View"] right view.decls entries [["Base"]] := meaning.transport visible

/-- For *every* lexical derivation in the other environment, the opened
name is private, even though the definition uses it. -/
example {es rs} (g : Block Ordinary ["View"] right view.decls es rs) :
    (es.foldl Namespace.overlay (.mk ["View"] [] [])).values.lookup "secret" = none := by
  rw [← (meaning.agree g visible Ordinary.agree).1]
  rfl

-- Layout alone cannot fix the spellings introduced by an adapter.
-- This pair supplies no evidence of acceptance by either code policy.
private def src := view.decls[1]'(by decide)
private def scope : Scope := { path := ["View"], visible := base, adapted := true, remaining := [src] }
private def pub (extra : Bool) : Publication :=
  { values := ["copy"], aliases := if extra then [("also", ["View", "copy"])] else [] }

private theorem alternative (extra : Bool) :
    Layout .hol scope [src] (scope.install (pub extra) src.val) [.install scope src (pub extra)] := by
  refine .step (xs := [.install scope src (pub extra)]) (ys := []) ?_ (.done rfl rfl rfl)
  exact .install rfl rfl rfl (by cases extra <;> decide +kernel) rfl (fun h => by cases h) rfl

example : (scope.install (pub true) src.val).exports.values.lookup "also" = some ["View", "copy"] ∧
    (scope.install (pub false) src.val).exports.values.lookup "also" = none := by decide +kernel

-- Both layouts keep the imported value private. Checking just the
-- written binder would miss the spelling added by the second adapter.
example (extra : Bool) : (scope.install (pub extra) src.val).exports.values.lookup "secret" = none :=
  (alternative extra).lexical.private_value (checkPrivate_sound (by cases extra <;> decide +kernel))

example : checkPrivate ["View"] [src] [.install scope src (pub true)] "also" = false ∧
    checkPrivate ["View"] [src] [.install scope src (pub false)] "also" = true := by decide +kernel

private def dependency := ("base.lem", "let {hol} secret = true let {isabelle} secret = false")
private def hidden := ("hidden.lem", "let secret = true")
private def main := ("view.lem", "import Base
module Local = struct open Base val copy : bool
  declare ascii_rep function copy = `published` let copy = secret end
module Public = struct include Base end
module Alias = Public
assert test : Local.published")

private def check (t : Surface.Target) (inputs : Sources) (order : List String) : Bool :=
  match Standard.linkSources t inputs with
  | .error _ => false
  | .ok result =>
    let b := result.development
    let f := b.order.find? (·.filename == "view.lem")
    let ns := publicNames b.exports
    let key := fun p => ((ns.resolve default ("View" :: p)).toOption.map Subtype.val)
    b.order.map (·.filename) == order && (b.claim? ["View", "test"]).map (·.run) == some (t == .hol) &&
      f.any (fun file => checkPrivate ["View"] file.decls b.files.jobs "secret") &&
      key ["secret"] == none && key ["Local", "secret"] == none &&
      key ["Local", "published"] == some ["View", "Local", "copy"] &&
      key ["Public", "secret"] == some ["Base", "secret"] &&
      key ["Alias", "secret"] == some ["Base", "secret"]

-- Moving Hidden before View changes the preceding world and registry.
-- Switching target changes the value observed at the same exported key.
#guard [Surface.Target.hol, .isabelle].all fun t =>
  check t [dependency, main, hidden] ["base.lem", "view.lem", "hidden.lem"] &&
  check t [hidden, dependency, main] ["hidden.lem", "base.lem", "view.lem"]

end Silmaril.Logic.Lem.Elaboration.Lexical.Tests
