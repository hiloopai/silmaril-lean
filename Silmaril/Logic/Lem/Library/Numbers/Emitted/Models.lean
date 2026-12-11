module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Cartesian.Casts
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Branches.Isabelle
public import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Domains.Defs

/-! # Shared target interpretations for the numerical kernel exports -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted

open Standard.VerifiedTargets.Emitted
open Arithmetic

/-- Serialize the substituted declarations' original schemes using the
HOL4 reader's qualified type operators. Equality is built into HOL4. -/
def Cartesian.principal? (q : HOL4.QName) : Option Fields :=
  let render := @HOL4.FromLem.Basic.Lowering.Domains.typeFields
  if q = ⟨"min","="⟩ then
    some (render (HOL4.FromLem.Basic.cmpTy (.var 0 : HOL4.Ty (HOL4.FromLem.Word.ops Cartesian.scalarHeads) 1)))
  else ((Cartesian.signature Cartesian.scalar).lookup q).map (fun s => render s.type)

namespace Slots
universe u

/-- This table contains exactly the instances read in the supplied rows.
The shared layout deduplicates references before assigning slots. -/
def used (rows : List Fields) : ImportsTable F :=
  ⟨(table true).name, (rows.filterMap fun xs => read (table true) (xs.take 4) .bool xs).flatMap Lem.ToHOL.refs⟩

def locals (rows : List Fields) := (table true).batchDomains [] rows

variable {rows : List Fields} {xs : Fields} {v : Closed F .bool}

theorem uses (hit : xs ∈ rows) (e : read (table true) (xs.take 4) .bool xs = some v) :
    Lem.ToHOL.refs v ⊆ (used rows).instances :=
  fun _ h => List.mem_flatMap.mpr ⟨v,List.mem_filterMap.mpr ⟨xs,hit,e⟩,h⟩

private theorem resolved {r} (hr : r ∈ (used rows).instances) :
    (table true).find ((table true).name r) r.type = some r := by
  obtain ⟨v,h,ref⟩ := List.mem_flatMap.mp hr
  obtain ⟨_,_,e⟩ := List.mem_filterMap.mp h
  exact (read_exact e).2.2 r ref

noncomputable section

private theorem slot_key {p q} (hp : p ∈ (used rows).instances) (hq : q ∈ (used rows).instances)
    (e : (used rows).slot p = (used rows).slot q) :
    (table true).name p = (table true).name q ∧ p.type = q.type := by
  have a := (used rows).name_slot (locals rows) hp
  rw [e, (used rows).name_slot (locals rows) hq] at a
  exact Prod.mk.inj (Option.some.inj a.symm)

private theorem same_instance {p q} (hp : p ∈ (used rows).instances) (hq : q ∈ (used rows).instances)
    (h : (table true).name p = (table true).name q ∧ p.type = q.type) : p = q := by
  have a := resolved hp
  rw [h.1,h.2,resolved hq] at a
  exact Option.some.inj a.symm

/-- Occurrences in different propositions have one slot if and only
if their printed names and ground types agree. -/
theorem slot_iff {p q} (hp : p ∈ (used rows).instances) (hq : q ∈ (used rows).instances) :
    (used rows).slot p = (used rows).slot q ↔ (table true).name p = (table true).name q ∧ p.type = q.type :=
  ⟨slot_key hp hq, fun h => congrArg (used rows).slot (same_instance hp hq h)⟩

abbrev room (rows : List Fields) :=
  (Isabelle.rooms.{u} Isabelle.HOL.axioms).obj ((used rows).layout (locals rows)).sign

def sentence (hit : xs ∈ rows) (e : read (table true) (xs.take 4) .bool xs = some v) :=
  (used rows).sentence (locals rows) v ((table true).domains_of_read hit e) (uses hit e)

abbrev Aligned (N : (room.{u} rows).Mod) :=
  Lem.ToHOL.Representation ((used rows).binding (locals rows)) model Fin.elim0 N.obj.as.object

theorem iff {N : (room.{u} rows).Mod} (A : Aligned N)
    (hit : xs ∈ rows) (e : read (table true) (xs.take 4) .bool xs = some v) :
    Isabelle.Pure.Valid N.obj.as (sentence hit e) ↔ (table true).truth? model xs = some true := by
  erw [ImportsTable.truth?,e,Option.map_some,Option.some.injEq]
  exact (used rows).sentence_iff (locals rows) model N A v _ _

theorem source_iff {ss k} {d : Standard.Linked .isabelle ss} (o : Observation d k xs)
    {N : (room.{u} rows).Mod} (A : Aligned N) (hit : xs ∈ rows) :
    Isabelle.Pure.Valid N.obj.as (sentence hit o.decoded) ↔ o.named.Holds := by
  have obs : (table true).truth? model xs = some o.named.claim.run := o.observed
  rw [iff A hit o.decoded, obs, Option.some.injEq]; rfl

/-- One model for all comparisons on these fields. No input
assumption specifies which of the source propositions are true. -/
theorem shared_sources (rows : List Fields) :
    ∃ N : (room.{0} rows).Mod, Nonempty (Aligned N) ∧ ∀ {ss k xs} {d : Standard.Linked .isabelle ss}
      (o : Observation d k xs) (hit : xs ∈ rows),
      let q := o.named.claim
      Isabelle.Pure.Valid N.obj.as (sentence hit o.decoded) ↔
        @Core.Term.value _ q.origin.types _ _ q.origin.runtime q.checked.term Fin.elim0 = true :=
  let b := (used rows).binding (locals rows)
  let A := b.representation model Fin.elim0
  ⟨Isabelle.HOL.model (b.model model Fin.elim0), ⟨A⟩, fun o hit => (source_iff o A hit).trans o.named.holds_iff⟩

def Satisfied (rows : List Fields) (N : (room.{u} rows).Mod) : Prop :=
  Nonempty (Aligned N) ∧ ∀ xs (hit : xs ∈ rows),
    ∃ v, ∃ e : read (table true) (xs.take 4) .bool xs = some v, Isabelle.Pure.Valid N.obj.as (sentence hit e)

abbrev Certified := {xs : Fields // (table true).truth? model xs = some true}

private theorem observed {N : (room.{u} rows).Mod} (R : Aligned N)
    (hit : xs ∈ rows) (yes : (table true).truth? model xs = some true) :
    ∃ v, ∃ e : read (table true) (xs.take 4) .bool xs = some v, Isabelle.Pure.Valid N.obj.as (sentence hit e) := by
  obtain ⟨v,e,_⟩ := Option.map_eq_some_iff.mp yes
  exact ⟨v,e,(iff R hit e).mpr yes⟩

private theorem all {cs : List Certified} {N : (room.{u} (cs.map Subtype.val)).Mod} (R : Aligned N) :
    Satisfied (cs.map Subtype.val) N := by
  refine ⟨⟨R⟩,fun xs hit => ?_⟩
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hit
  exact observed R hit c.property

theorem joint (cs : List Certified) : ∃ N, Satisfied.{0} (cs.map Subtype.val) N :=
  let b := (used (cs.map Subtype.val)).binding (locals (cs.map Subtype.val))
  ⟨Isabelle.HOL.model (b.model model Fin.elim0),all (b.representation model Fin.elim0)⟩

end
end Slots
end Silmaril.Logic.Lem.Library.Numbers.Emitted
