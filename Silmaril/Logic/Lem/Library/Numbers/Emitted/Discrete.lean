module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Order
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Emitted.Order

/-! # Named numerical claims and deep target truth -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Arithmetic

open Core Standard.VerifiedTargets.Emitted

variable {t ss} (d : Standard.Linked t ss) (key : Elaboration.Key) (xs : Fields)

theorem Dictionary.selected {k alt} (L : Dictionary d k alt)
    (r : Scalar.Comparison) (on : t = .hol ∨ t = .isabelle) :
    Source.eval d (L.op r) =
      fun x y => k.test r ((Kind.num k).view alt d.prepared.types x) ((Kind.num k).view alt d.prepared.types y) :=
  Proofs.selected r on L

theorem Ordered.value {q : Shallow.NamedClaim d.development key} {u} (s : Ordered d q u) :
    eval u = q.claim.run := Proofs.ordered s

/-- Both the name and the typed kernel read must refer to this particular
assertion of this particular link. -/
structure Observation where
  named : Shallow.NamedClaim d.development key
  term : Closed F .bool
  read : (Subject.claim named).decode (table (t == .isabelle)) xs = some term
  matched : Matched d named term ⊕ Ordered d named term

def observe? : Option (Observation d key xs) := do
  if h : (d.development.claim? key).isSome then
    let q := Shallow.namedClaim d.development key h
    let some x := ((Subject.claim q).decode (table (t == .isabelle)) xs).attach | none
    if let some p := match? d q x.val then
      return ⟨q, x.val, x.property, .inl p⟩
    let some s := ordered? d q x.val | none
    return ⟨q, x.val, x.property, .inr s⟩
  else none

variable {d key xs}

namespace Observation

theorem value (c : Observation d key xs) : eval c.term = c.named.claim.run :=
  c.matched.elim (fun p => Bool.eq_iff_iff.mpr p.iff) (fun p => p.value)

theorem decoded (c : Observation d key xs) :
    Standard.VerifiedTargets.Emitted.read (table (t == .isabelle)) (xs.take 4) .bool xs = some c.term := by
  have e := c.read
  rw [Subject.decode, ((Subject.claim c.named).fields e).1, Option.bind_some] at e; exact e

theorem observed (c : Observation d key xs) :
    (table (t == .isabelle)).truth? model xs = some c.named.claim.run := by
  rw [ImportsTable.truth?, c.decoded]; exact congrArg some c.value

open HOL4.FromLem in
theorem hol4_iff {d : Standard.Linked .hol ss} (c : Observation d key xs)
    {O : HOL4.TypeOps} {S : HOL4.Signature O} {B : HOL4.FromLem.Library O}
    (g : Globals B F S 0) (K : HOL4.KernelModel O)
    (std : @HOL4.FromLem.Standard _ Native.D B K.families)
    (ok : OnUses (Globals.AgreesAt g model (K.restrict S) Fin.elim0) c.term) :
    (HOL4.kernelRoom O).Sat (.mk K)
      (translateWith (Δ := []) g c.term (fun i => i.elim0)).lower ↔ c.named.Holds := by
  have h := eq_of_heq (ground_eq _ _ _ _ std ok)
  exact (HOL4.sat_lower K _).trans (iff_of_eq (congrArg (· = true) (h.trans c.value)))

universe u

theorem isabelle_iff {d : Standard.Linked .isabelle ss} (c : Observation d key xs)
    (N : ((Isabelle.rooms.{u} Isabelle.HOL.axioms).obj (ToIsabelle.frame c.term).sig).Mod)
    (R : Lem.ToHOL.Representation (ToIsabelle.frame c.term).binding model Fin.elim0 N.obj.as.object) :
    Isabelle.Pure.Valid N.obj.as (ToIsabelle.fits c.term).sentence ↔ c.named.Holds :=
  (ToIsabelle.represented_valid c.term.close _ Fin.elim0 N R).trans
    ⟨fun h => c.value.symm.trans (h _), fun h env => by
      rw [show env = (fun i => i.elim0) from funext fun i => i.elim0]; exact c.value.trans h⟩

end Observation
end Silmaril.Logic.Lem.Library.Numbers.Emitted.Arithmetic
