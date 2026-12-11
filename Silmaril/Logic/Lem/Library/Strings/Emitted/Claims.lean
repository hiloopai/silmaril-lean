module

public import Silmaril.Logic.Lem.Library.Strings.Emitted.Expressions
import Silmaril.Proofs.Logic.Lem.Library.Strings.Emitted.Expressions

/-! # Relating a decoded native conclusion to its named assertion -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Strings.Emitted
open Core Elaboration Standard.VerifiedTargets.Emitted
open Numbers.Emitted (Closed)

variable {w : World} {base : TypeModel} {b : Source.Inputs w base}

theorem Compared.value {v u} (c : Compared b v u) : eval u = Source.value b v := Proofs.compared c

theorem empty_value (isa : Bool) : eval (emptyCase isa) = Source.value b (Source.emptyCase b) :=
  Proofs.empty isa

theorem Source.normal_eq (c : Claim w) : Source.value b (Source.normal b c.term) = c.run :=
  Proofs.run b c

inductive Match (b : Source.Inputs w base) (isa : Bool) : Closed w.frag .bool → Closed F .bool → Type
  | equality {v u} (c : Compared b v u) : Match b isa v u
  | empty : Match b isa (Source.emptyCase b) (emptyCase isa)

def match? (b : Source.Inputs w base) (isa : Bool) (v : Closed w.frag .bool) (u : Closed F .bool) :
    Option (Match b isa v u) := do
  if let some c := compare? b v u then return .equality c
  let ⟨e⟩ ← same? (emptyCase isa) u
  let ⟨h⟩ ← Source.same? (Source.emptyCase b) v
  return cast (congrArg₂ (Match b isa) h e) .empty

variable {r I fs} (d : DevelopmentWith r I fs) (s : Source.Inputs d.world base) (key : Key) (xs : Fields)

structure Observation where
  named : Shallow.NamedClaim d key
  term : Closed F .bool
  read : (Subject.claim named).decode (table (r.target == .isabelle)) xs = some term
  range : byteRange term.erase
  comparison : Match s (r.target == .isabelle) (Source.normal s named.claim.term) term

def observe? : Option (Observation d s key xs) := do
  if h : (d.claim? key).isSome then
    let q := Shallow.namedClaim d key h
    let isa := r.target == .isabelle
    let some x := ((Subject.claim q).decode (table isa) xs).attach | none
    let some c := match? s isa (Source.normal s q.claim.term) x.val | none
    if h : byteRange x.val.erase then return ⟨q,x.val,x.property,h,c⟩
    else none
  else none

variable {d s key xs}

theorem Match.value {v u isa} (m : Match b isa v u) : eval u = Source.value b v :=
  match m with
  | .equality c => c.value
  | .empty => empty_value _

namespace Observation
variable (o : Observation d s key xs)

theorem value : eval o.term = o.named.claim.run :=
  o.comparison.value.trans (Source.normal_eq _)

theorem observed :
    (table (r.target == .isabelle)).truth? model xs = some o.named.claim.run := by
  have e := o.read
  rw [Subject.decode, ((Subject.claim o.named).fields e).1, Option.bind_some] at e
  rw [ImportsTable.truth?, e]; exact congrArg some o.value

theorem sentence_iff : eval o.term = true ↔
    o.named.claim.obligation.sentence.holds (Development.runtime d.world) := by
  rw [Development.concrete_iff, o.value]; rfl

open HOL4.FromLem in
theorem hol4_iff
    {O : HOL4.TypeOps} {S : HOL4.Signature O} {B : HOL4.FromLem.Library O}
    (g : Globals B F S 0) (K : HOL4.KernelModel O)
    (std : @HOL4.FromLem.Standard O D B K.families)
    (ok : OnUses (Globals.AgreesAt g model (K.restrict S) Fin.elim0) o.term) :
    (HOL4.kernelRoom O).Sat (.mk K)
      (translateWith (Δ := []) g o.term (fun i => i.elim0)).lower ↔ o.named.Holds := by
  have h := eq_of_heq (Numbers.Emitted.ground_eq _ _ _ _ std ok)
  exact (HOL4.sat_lower K _).trans (iff_of_eq (congrArg (· = true) (h.trans o.value)))

universe u
theorem isabelle_iff
    (N : ((Isabelle.rooms.{u} Isabelle.HOL.axioms).obj (ToIsabelle.frame o.term).sig).Mod)
    (R : Lem.ToHOL.Representation (ToIsabelle.frame o.term).binding model Fin.elim0 N.obj.as.object) :
    Isabelle.Pure.Valid N.obj.as (ToIsabelle.fits o.term).sentence ↔ o.named.Holds :=
  (ToIsabelle.represented_valid o.term.close _ Fin.elim0 N R).trans
    ⟨fun h => o.value.symm.trans (h _), fun h env => by
      rw [show env = (fun i => i.elim0) from funext fun i => i.elim0]; exact o.value.trans h⟩

end Observation
end Silmaril.Logic.Lem.Library.Strings.Emitted
