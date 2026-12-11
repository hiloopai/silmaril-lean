module

import Silmaril.Logic.Lem.Pattern.Source.Whole.Families.Read
import Silmaril.Logic.Lem.CrossTarget.Scheduled.Defs
import Silmaril.Logic.Lem.Library.Collections.Client.SetPatterns
import all Silmaril.Logic.Lem.Standard.Carriers
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Notation
meta import Lean.Util.CollectAxioms

/-! # Reading both original pattern declarations in their preceding worlds

Reduced imports from rems-project/lem 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd,
library/{list,string,set}.lem. See NOTICES/Lem/LICENSE.
-/

namespace Silmaril.Logic.Lem.Pattern.Source.Whole.Families.Tests
open Elaboration Library CrossTarget.Scheduled
open scoped Shallow

private def strings := lem_files% [
  "list.lem" => "val (::) : forall 'a. 'a -> list 'a -> list 'a",
  "string.lem" => "open import List
val toCharList : string -> list char
val toString : list char -> string
val string_case : forall 'a. string -> 'a -> (char -> string -> 'a) -> 'a
let string_case s c_empty c_cons =
  match (toCharList s) with
    | [] -> c_empty
    | c :: cs -> c_cons c (toString cs)
  end
val empty_string : string
let inline empty_string = \"\"
val cons_string : char -> string -> string
let inline cons_string c s = toString (c :: toCharList s)
declare pattern_match exhaustive string = [ empty_string; cons_string ] string_case"]

variable {ss : Sources} {t : Surface.Target} (b : Standard.Linked t ss)

private def cuts :=
  (sites b.development.files).filter fun a => a.decl.val matches .directive (.patternMatch ..)

private def read (a : Site b.development.world) :=
  let bundle := Reconstruction.Whole.Bundle.ofInstall (reader b.prepared (.refl _))
  bundle.install (a.rules (d := .standard b)) (a.types (d := .standard b)) a.install

/-- Keep the original job available while changing one premise at a time. -/
private def controls (a : Site b.development.world) : Bool :=
  let test (node : Surface.DeclNode) := (issued? b.prepared a.install.extension a.scope
    {a.decl with val := node} a.pub).isNone
  match a.decl.val with
  | .directive (.patternMatch ts flag id ps names elim) =>
    test (.directive (.patternMatch ts (!flag) id ps names elim)) &&
    test (.directive (.patternMatch ts flag id ps names.reverse elim)) &&
    test (.directive (.patternMatch ts flag id ps names none)) &&
    (issued? b.prepared a.install.extension a.scope a.decl {}).isNone &&
    (issued? b.prepared (a.install.extension.comp (.id _)) a.scope a.decl a.pub).isNone &&
    (flag || (issued? {b.prepared with collections? := none} a.install.extension a.scope a.decl a.pub).isNone) &&
    (issued? b.prepared a.install.extension {a.scope with path := ["Other"]} a.decl a.pub).isNone
  | _ => false

private def report :=
  (cuts b).map fun a => (a.scope.path, (read b a).isSome, controls b a)

private def Recovered (k : Key) : Prop :=
  ∃ a ∈ cuts b, a.scope.path = k ∧
    ∃ x : Reconstruction.Whole.Installation (contract b.prepared) a.install.extension a.scope a.decl a.pub,
      law b.prepared (.refl _) x

private theorem certified_site (k : Key) (ok : report b = [(k, true, true)]) : Recovered b k := by
  have mem : (k, true, true) ∈ report b := by rw [ok]; exact List.mem_singleton_self _
  obtain ⟨a, ha, eq⟩ := List.mem_map.mp mem
  exact ⟨a, ha, congrArg Prod.fst eq, ((read b a).get (congrArg (·.2.1) eq)).down⟩

variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)

private def bytesDev := strings.standard t (by rcases on with rfl | rfl <;> lem_rfl)

private theorem bytes_ok : report (bytesDev t on) = [(["String"], true, true)] := by
  rcases on with rfl | rfl <;> lem_rfl

private theorem sets_ok : report (Collections.Client.SetPatterns.linked t on) = [(["Set"], true, true)] := by
  rcases on with rfl | rfl <;> lem_rfl

private theorem recovered :
    Recovered (bytesDev t on) ["String"] ∧ Recovered (Collections.Client.SetPatterns.linked t on) ["Set"] :=
  ⟨certified_site _ _ (bytes_ok t on), certified_site _ _ (sets_ok t on)⟩

run_elab do
  for n in [``reader, ``Registered.meaning, ``Header.bindings, ``Cases.Inverse.matches_empty, ``Cases.Inverse.matches_more,
      ``Cases.Inverse.miss, ``bytes_exhaustive, ``recovered] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Pattern.Source.Whole.Families.Tests
