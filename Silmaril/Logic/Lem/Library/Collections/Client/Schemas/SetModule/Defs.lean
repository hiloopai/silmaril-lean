module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Cases.Thms
public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Iteration.Closed.Thms
public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Split.Closed
public import Silmaril.Logic.Lem.CrossTarget.Source
public import Silmaril.Logic.Lem.Shallow.Focused

/-! # Select a proof-producing rule for the original Set and Set_extra claims -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.SetModule
open Core Elaboration

variable {t r fs} {p : Standard.Prepared t} (b : DevelopmentWith r p.types fs)
    (part : Component p.rules r p.types) (imports : Imports p b)
    (gov : CrossTarget.Scheduled.SpecPolicy p r) (h : Carriers b.world.types)
    (order : Option (Enumeration.Inputs b.world × Enumeration.Conversion h))

/-- Names guide the search. Every candidate must still be matched to the complete sentence. -/
def template? (hints : List Nat) (key : Key) (q : Sentence b.world.frag) : Option (Equations.Valid b.world) := do
  let k := Literals.codec p b part
  let core := [Site.refl, .irrefl, .strict, .pointwise .union, .pointwise .inter, .pointwise .diff, .univ]
  if let some s := core.find? (·.key == key) then rule? b imports s
  else if let some s := [Finite.Laws.Site.nullSize, .singletonSize, .subsetEq, .subsetDef, .filterEmpty,
      .filterInsert].find? (·.key == key) then Finite.Laws.rule? b imports part s q
  else if let some s := [Finite.Choice.Site.sing, .member].find? (·.key == key) then
    Finite.Choice.rule? b imports part s
  else if let some s := [Finite.Comprehension.Site.big, .sigma, .cross].find? (·.key == key) then
    Finite.Comprehension.rule? b imports part h s q
  else
    let name := key.getLastD ""
    let literal := Literals.rule? b imports k
    let equation := Equations.rule? b imports k
    if name.startsWith "in_univ_" then literal .universal q
    else if name.startsWith "in_" then literal .member q
    else if name.startsWith "isSubsetOf_" then literal .subset q
    else if name.startsWith "empty_" then equation .empty q
    else if name.startsWith "union_" then equation .union q
    else if name.startsWith "insert_" then equation .insert q
    else if name.startsWith "fromList_" then equation .fromList q
    else if name == "choose_3" then literal .choice q
    else if name.startsWith "choose_" then equation .choose q
    else if name.startsWith "size_" then Enumeration.sizeRule? b imports part h hints q
    else if name.startsWith "toList_" then Enumeration.unorderedRule? b imports part h hints q
    else if name.startsWith "toOrderedList_" then do
      let (T,u) ← order
      Enumeration.orderedRule? b part h hints T u q
    else none

abbrev Reader := (key : Key) → Option (Finite.Signed b key)

/-- A template can prove a claim. The closed checkers can also refute it.
The defaults suffice for the pinned Set files. -/
def read? (hints : List Nat := List.range 25) (fuel : Nat := 16) (steps : Nat := 3) : Reader b := fun key => do
  if let some c := certify? b key (template? b part imports h order hints key) then
    return ⟨c.val, true, iff_of_true c.property rfl⟩
  let name := key.getLastD ""
  if name.startsWith "set_patterns_" then Finite.Cases.decide? b imports part h hints fuel key
  else if name.startsWith "lfp_" then Finite.Iteration.decide? b imports part gov h hints steps key
  else if name.startsWith "split_" then Finite.Split.decide? b part h hints key
  else if ["bigunion", "map_", "Sigma_", "cross_"].any (fun s => name.startsWith s) then
    Finite.Comprehension.decide? b part h hints key
  else Finite.decide? b imports part h hints key

def goals (path : Key) := b.obligations.filter fun q => q.key.dropLast == path

/-- All selected goals at this exact module path, in their original declaration worlds. -/
def Verified (path : Key) : Prop :=
  goals b path ≠ [] ∧ ∀ q ∈ goals b path, Shallow.originHolds q

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.SetModule
