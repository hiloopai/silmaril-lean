module

public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard
import Silmaril.Logic.Lem.CrossTarget.Defs
meta import Silmaril.Logic.Lem.CrossTarget.Defs

/-! # Unused foreign extrema in the pinned Set declarations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Extrema
open Elaboration
open scoped Shallow

-- Eq, SetType, the Maybe datatype and both extrema at 3802cb0 (NOTICES/Lem/LICENSE).
def files := lem_files% [
  "basic_classes.lem" => "class ( Eq 'a )\x20
  val (=) [`isEqual`] : 'a -> 'a -> bool
  val (<>) [`isInequal`] : 'a -> 'a -> bool
end
type ordering = LT | EQ | GT
class ( SetType 'a )\x20
  val {ocaml;coq} setElemCompare : 'a -> 'a -> ordering
end",
  "maybe.lem" => "type maybe 'a =\x20
  | Nothing
  | Just of 'a",
  "set.lem" => "open import Basic_classes Maybe
val findMin : forall 'a.  SetType 'a, Eq 'a => set 'a -> maybe 'a\x20
val findMax : forall 'a.  SetType 'a, Eq 'a => set 'a -> maybe 'a\x20
declare ocaml target_rep function findMin = `Pset.min_elt_opt`\x20
declare ocaml target_rep function findMax = `Pset.max_elt_opt`
declare isabelle target_rep function findMin = `Elf_Types_Local.find_min_element`
declare isabelle target_rep function findMax = `Elf_Types_Local.find_max_element`
declare hol target_rep function findMin = `ARB`
declare hol target_rep function findMax = `ARB`"]

private def sources {ss} (_ : Shallow.Parsed ss) := ss

variable (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)

def linked := files.standard t (by rcases ok with rfl | rfl <;> lem_rfl)

theorem linked_ok : Standard.linkSources t _ = .ok (linked t ok) :=
  files.standard_ok _

def valid {target ss} (d : Standard.Linked target ss) (o : Op) : Bool :=
  let b := d.development
  let k := o.slot.key
  letI := Library.Adapter.sameScheme
  b.separated && b.world.vacant k &&
    decide ((publicNames b.exports).unavailable k = some o.slot.profile.plain) &&
    b.files.jobs.any (fun j => match j with
      | .install s ⟨_, .spec x none ty⟩ p =>
        let inventory := Classes.Adapter.inventory
          (d.prepared.classes.readNotes (w := b.world) b.files.extension.rules_eq) s.visible
        p.qualifiedUnavailable.isSome && s.key x.val == k &&
          (checkSource target s inventory o ⟨ty.body.span, .spec x none ty⟩).isOk
      | _ => false) &&
    d.foreignSites.any (fun j => match j with
      | .install _ ⟨_, .directive (.termRep ..)⟩ p => decide (p = Lists.publication k)
      | _ => false)

theorem retained : [Op.findMin, .findMax].all (valid (linked t ok)) := by
  rcases ok with rfl | rfl <;> lem_rfl

private def mutate (s u : String) : Sources :=
  (sources files).map fun (f, x) => (f, if f == "set.lem" then x.replace s u else x)

#guard (CrossTarget.linkSources (sources files)).isOk
#guard !(Standard.linkSources .hol (mutate "SetType 'a, Eq 'a" "Eq 'a, SetType 'a")).isOk
#guard !(Standard.linkSources .isabelle (mutate "Eq 'a" "SetType 'a")).isOk
#guard !(Standard.linkSources .hol (mutate "SetType 'a, Eq 'a => " "")).isOk
#guard !(Standard.linkSources .isabelle (mutate "find_min_element" "find_max_element")).isOk
#guard !(Standard.linkSources .hol (mutate "findMin = `ARB`" "findMin = `MIN`")).isOk
#guard !(Standard.linkSources .hol (sources files ++ [
  ("client.lem", "open import Set let escaped = findMin")])).isOk
#guard !(Standard.linkSources .isabelle (sources files ++ [
  ("client.lem", "open import Set let escaped = Set.findMax")])).isOk

end Silmaril.Logic.Lem.Library.Collections.Client.Extrema
