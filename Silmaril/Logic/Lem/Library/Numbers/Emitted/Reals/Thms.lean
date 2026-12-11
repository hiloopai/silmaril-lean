module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals.Power
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Emitted.Reals.Native

/-! # Compare mathematical real assertions in the complete link and the kernel export -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals
open Core Standard.VerifiedTargets.Emitted

theorem native_valid (isa : Bool) : Supplies (model isa) (nativeInputs isa) := Proofs.supplies isa

def predicate? (isa : Bool) (v : Closed F .bool) : Option Predicate :=
  inspectTerm (nativeInputs isa) v (fun i => i.elim0)

theorem predicate_eq {isa v p} (h : predicate? isa v = some p) :
    letI := D .unit
    v.value (model isa) Fin.elim0 = p.run :=
  inspect_valid (native_valid isa) v p h

/-- Inspect a literal native read without attempting to compute with real numbers. -/
def readTruth? (isa : Bool) (xs : Fields) : Option Bool :=
  (read (table isa) (xs.take 4) .bool xs).bind fun v => (predicate? isa v).map Predicate.run

theorem readTruth_eq {isa xs b} (e : readTruth? isa xs = some b) :
    (table isa).truth? (model isa) xs = some b := by
  obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨p,hp,eq⟩ := Option.map_eq_some_iff.mp h
  rw [ImportsTable.truth?,hv]; exact congrArg some ((predicate_eq hp).trans eq)

variable {t ss} (d : Standard.Linked t ss) (bs : Inputs d) (k : Elaboration.Key) (xs : Fields)

/-- The two analyses must return the same comparison, operands and negation. -/
structure Observation where
  named : Shallow.NamedClaim d.development k
  term : Closed F .bool
  read : (Subject.claim named).decode (table (t == .isabelle)) xs = some term
  predicate : Predicate
  nonconstant : predicate.comparison
  src : (sourcePredicate? d bs named).map Subtype.val = some predicate
  tgt : predicate? (t == .isabelle) term = some predicate

def observe? : Option (Observation d bs k xs) := do
  if h : (d.development.claim? k).isSome then
    let q := Shallow.namedClaim d.development k h
    let isa := t == .isabelle
    let some x := ((Subject.claim q).decode (table isa) xs).attach | none
    let some p := (predicate? isa x.val).attach | none
    if ok : p.val.comparison ∧ (sourcePredicate? d bs q).map Subtype.val = some p.val then
      return ⟨q, x.val, x.property, p.val, ok.1, ok.2, p.property⟩
    else none
  else none

variable {d bs k xs}

namespace Observation

theorem source_eq (c : Observation d bs k xs) : c.named.claim.run = c.predicate.run := by
  obtain ⟨s,_,e⟩ := Option.map_eq_some_iff.mp c.src
  exact s.property.trans (congrArg Predicate.run e)

theorem value (c : Observation d bs k xs) :
    letI := D .unit
    c.term.value (model (t == .isabelle)) Fin.elim0 = c.named.claim.run :=
  (predicate_eq c.tgt).trans c.source_eq.symm

theorem observed (c : Observation d bs k xs) :
    (table (t == .isabelle)).truth? (model (t == .isabelle)) xs = some c.named.claim.run := by
  have e := c.read
  rw [Subject.decode, ((Subject.claim c.named).fields e).1, Option.bind_some] at e
  rw [ImportsTable.truth?, e]; exact congrArg some c.value

open HOL4.FromLem in
theorem hol4_iff {d : Standard.Linked .hol ss} {bs} (c : Observation d bs k xs)
    {O : HOL4.TypeOps} {S : HOL4.Signature O} {B : HOL4.FromLem.Library O}
    (g : Globals B F S 0) (K : HOL4.KernelModel O)
    (std : @HOL4.FromLem.Standard _ (D .unit) B K.families)
    (ok : OnUses (Globals.AgreesAt g (model false) (K.restrict S) Fin.elim0) c.term) :
    (HOL4.kernelRoom O).Sat (.mk K)
      (translateWith (Δ := []) g c.term (fun i => i.elim0)).lower ↔ c.named.Holds := by
  have h := eq_of_heq (ground_eq _ _ _ _ std ok)
  exact (HOL4.sat_lower K _).trans (iff_of_eq (congrArg (· = true) (h.trans c.value)))

universe u

theorem isabelle_iff {d : Standard.Linked .isabelle ss} {bs} (c : Observation d bs k xs)
    (N : ((Isabelle.rooms.{u} Isabelle.HOL.axioms).obj (ToIsabelle.frame c.term).sig).Mod)
    (rep : Lem.ToHOL.Representation (ToIsabelle.frame c.term).binding (model true) Fin.elim0 N.obj.as.object) :
    Isabelle.Pure.Valid N.obj.as (ToIsabelle.fits c.term).sentence ↔ c.named.Holds :=
  (ToIsabelle.represented_valid c.term.close _ Fin.elim0 N rep).trans
    ⟨fun h => c.value.symm.trans (h _), fun h env => by
      rw [show env = (fun i => i.elim0) from funext fun i => i.elim0]; exact c.value.trans h⟩

end Observation
end Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals
