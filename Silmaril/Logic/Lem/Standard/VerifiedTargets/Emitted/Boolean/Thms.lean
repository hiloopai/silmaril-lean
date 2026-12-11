module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Boolean.Targets
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Operations.Claims
import Silmaril.Proofs.Logic.Lem.Standard.VerifiedTargets.Emitted.Boolean.Targets
import Silmaril.Proofs.Logic.Lem.Standard.VerifiedTargets.Emitted.Boolean

/-! # Checking Boolean output independently of the source interpretation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Boolean

open Core Library.Boolean

/-- Each decision tree implements the ordinary Boolean operation, even
in a larger link. No equality or assignment on the enclosing claim. -/
theorem realizes (w : Elaboration.World) (ok : w.rules.isSome) (r : Ref fragment 0) :
    letI := w.types
    Emitted.realizes (source w) w.runtime native model r :=
  Proofs.realizes w ok r

variable {t} {ss : Elaboration.Sources} (d : Standard.Linked t ss)
  {k : Elaboration.Key} (q : Shallow.NamedClaim d.development k)

def inspect (xs : Fields) (u : Elaboration.ClosedBool fragment) :=
  checkExpansion (.claim q) (fun _ => true) (table (t == .isabelle)) xs symbolEq
    (source d.development.world) native u

theorem value {xs u}
    (c : Expanded (.claim q) (fun _ => true) (table (t == .isabelle)) xs (source d.development.world) native u) :
    letI := d.development.world.types
    c.term.value model Fin.elim0 = q.claim.run :=
  c.value (Development.adaptedModel d.development).property
    (fun r _ => realizes _ (by rw [d.development.files.extension.rules_eq]; rfl) r)

/-- An untrusted second proposal for a source that used xor instead
of negated equivalence. Both comparisons still have to succeed. -/
def propose : {j : Nat} → Core.Linked fragment 0 j → Core.Linked fragment 0 j
  | _, .app (.global ⟨_, .op .neg, _⟩) (.app (.app (.global ⟨_, .op (.bin .equiv), _⟩) x) y) =>
    .app (.app (.global (ref (.bin .xor))) (propose x)) (propose y)
  | _, .app f x => .app (propose f) (propose x)
  | _, .lam a x => .lam a (propose x)
  | _, x => x

def reader : ClaimTable d.development.world fragment where
  names := table (t == .isabelle)
  compare := symbolEq
  left := source d.development.world
  right := native
  model := @model d.development.world.types
  law := realizes _ (by rw [d.development.files.extension.rules_eq]; rfl)
  retain := fun _ => true
  proposals := fun v => [propose v]

abbrev Observation (xs : Fields) := (reader d).Observation q xs

def observation? (xs : Fields) : Option (Observation d q xs) := (reader d).observe? q xs

/-- Truth and falsity are separate from comparison failure. No source
runtime or quantifier is executed. -/
def result? (xs : Fields) : Option {v : Bool // v = q.claim.run} :=
  (reader d).result? q xs

open HOL4.FromLem
variable {O : HOL4.TypeOps} {S : HOL4.Signature O} (B : HOL4.FromLem.Library O)

/-- No user constant interpretations enter the Boolean translation. -/
theorem operation {D : TypeModel} (N : HOL4.Model S) (x : Ref fragment 0) :
    Globals.AgreesAt (globals B) (@model D) N Fin.elim0 x :=
  Proofs.operation N B x

theorem hol4_iff {d : Standard.Linked .hol ss} {q : Shallow.NamedClaim d.development k} {xs u}
    (c : Expanded (.claim q) (fun _ => true) (table false) xs (source d.development.world) native u)
    (K : HOL4.KernelModel O) (std : @HOL4.FromLem.Standard _ d.development.world.types B K.families) :
    (HOL4.kernelRoom O).Sat (.mk K)
      (translateWith (S := S) (Δ := []) (globals B) c.term (fun i => i.elim0)).lower ↔ q.Holds := by
  have h := c.hol4 (Development.adaptedModel d.development).property (N := K.restrict S) std (globals B)
    (fun r _ => realizes _ (by rw [d.development.files.extension.rules_eq]; rfl) r)
    ((Mapping.onUses_iff _ _).mpr fun r _ => operation B _ r)
  exact (HOL4.sat_lower K _).trans (iff_of_eq (congrArg (· = true) (eq_of_heq h)))

/-- The independent truth tables yield a canonical Isabelle model.
Use Expanded.isabelle_claim for a different representing model. -/
theorem isabelle_iff {d : Standard.Linked .isabelle ss} {q : Shallow.NamedClaim d.development k} {xs u}
    (c : Expanded (.claim q) (fun _ => true) (table true) xs (source d.development.world) native u) :
    letI := d.development.world.types
    Isabelle.Pure.Valid (Isabelle.HOL.expand ((ToIsabelle.frame c.term).model model Fin.elim0))
      (ToIsabelle.fits c.term).sentence ↔ q.Holds :=
  c.isabelle_claim (Development.adaptedModel d.development).property
    (fun r _ => realizes _ (by rw [d.development.files.extension.rules_eq]; rfl) r)
    (Isabelle.HOL.model _) ((Lem.ToHOL.binding c.term).representation (@model d.development.world.types) Fin.elim0)

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Boolean
