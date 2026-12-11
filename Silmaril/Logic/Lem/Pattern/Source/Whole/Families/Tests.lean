module

import Silmaril.Logic.Lem.Pattern.Source.Whole.Families.Read
import Silmaril.Logic.Lem.CrossTarget.Scheduled.Defs
import Silmaril.Logic.Lem.Library.Collections.Client.SetPatterns
import Silmaril.Logic.Lem.Reconstruction.Whole.Standard
import Silmaril.Logic.Lem.Library.Standard.Thms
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

-- Cover the saved wrappers, the written empty literal and every
-- other job, in addition to checking the registration in isolation.
open Reconstruction.Whole in
private theorem string_jobs :
    (reportLinked (bytesDev t on)).map JobResult.accepted = [true,true,true,true,true,true,true] := by
  rcases on with rfl | rfl <;> lem_rfl

open Reconstruction.Whole in
private theorem string_link : (readLinked? (bytesDev t on)).isSome := by
  rw [← reportLinked_all (bytesDev t on)]
  exact (List.all_map (f := JobResult.accepted) (p := id)).symm.trans
    (congrArg (fun bs => bs.all id) (string_jobs t on))

private theorem conversions (op : Library.Scalar.External)
    (h : op = .toCharList ∨ op = .toString) :
    let d := bytesDev t on
    (Library.Adapter.Symbol.scalar op).Realized d.prepared.types d.development.world.frame := by
  let d := bytesDev t on
  let check := Library.Adapter.verifySymbol? d.prepared (.refl _) d.development (.scalar op)
  exact (check.get (by rcases on with rfl | rfl <;> rcases h with rfl | rfl <;> lem_rfl)).down

private theorem sets_ok : report (Collections.Client.SetPatterns.linked t on) = [(["Set"], true, true)] := by
  rcases on with rfl | rfl <;> lem_rfl

private theorem recovered :
    Recovered (bytesDev t on) ["String"] ∧ Recovered (Collections.Client.SetPatterns.linked t on) ["Set"] :=
  ⟨certified_site _ _ (bytes_ok t on), certified_site _ _ (sets_ok t on)⟩

run_elab do
  for n in [``reader, ``Registered.meaning, ``Header.bindings, ``Cases.Inverse.matches_empty, ``Cases.Inverse.matches_more,
      ``Cases.Inverse.miss, ``bytes_exhaustive, ``recovered, ``string_link, ``conversions] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Pattern.Source.Whole.Families.Tests
