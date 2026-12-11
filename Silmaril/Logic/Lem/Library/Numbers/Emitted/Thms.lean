module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Literals
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Emitted.Literals
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Emitted.Native
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Emitted.Source
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Emitted.Reconstruction

/-! # Compare the named source claims with closed and parameterized native terms -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted

open Core Standard.VerifiedTargets.Emitted
variable {t : Surface.Target} {ss : Elaboration.Sources} {d : Standard.Linked t ss}

theorem Source.EqualAt.iff {v a} (x : Source.EqualAt d v a) :
    @Term.value _ d.development.world.types _ _ d.development.world.runtime v Fin.elim0 = true ↔
      Source.eval d x.args.lhs = Source.eval d x.args.rhs := Proofs.equalAt x

theorem Source.Equality.iff {k a} {q : Shallow.NamedClaim d.development k} (x : Source.Equality d q a) :
    q.Holds ↔ Source.eval d x.args.lhs = Source.eval d x.args.rhs := Proofs.equality x

namespace Source
/-- The installation job and lookup are both for the primitive's own key and scheme. -/
theorem Entries.installed (on : t = .hol ∨ t = .isabelle) (L : Entries d) (p : Primitive) :
    eval d (use L p) = (op d p).value :=
  Proofs.symbol on L p (fun i => i.elim0)

variable (m : Methods d)

theorem Methods.literal_eq (k : Nat) : eval d (m.literal k) = Int.ofNat k :=
  Proofs.literal m k

theorem Methods.input_eq (c : Claim) : eval d (m.input c) = c.n := Proofs.input m c

/-- All three remaining tests are on source terms. The values follow
from the selected methods, the primitive installations and the constructor. -/
def Shape.recover {c q} (s : Shape d c q) (n : s.args.lhs = m.input c)
    (b : s.args.rhs = m.literal 4) (r : s.Right m) : Reconstruction d c q :=
  ⟨s,n ▸ m.input_eq c,b ▸ m.literal_eq 4,by exact Proofs.right m s n b r⟩

end Source

variable {c : Claim} {q : Shallow.NamedClaim d.development c.key}

namespace Source.Reconstruction
variable (s : Source.Reconstruction d c q)

theorem constructor_eq : Source.eval d s.args.op =
    fun n b : Int => Source.divide t (Rat.ofInt n) (Rat.ofInt b) := Proofs.constructor_eq s

theorem input_eq : Source.eval d s.bind.seed = c.input := Proofs.seed s

/-- The actual projected left operand under the let is the identity on every rational. -/
theorem projection_eq : Source.eval d (.lam s.expr.lhs) = (id : Rat → Rat) := Proofs.projection_eq s

include s in
theorem holds : q.Holds := Proofs.holds s

end Source.Reconstruction

namespace Native

variable (c : Claim) (z : Rat)

theorem signed_eq (isa : Bool) {m} {Γ : Ctx 0 m} (ρ : @Env _ _ D Fin.elim0 Γ) :
    letI := D
    (signed isa c).eval (model isa z) Fin.elim0 ρ = c.n := Proofs.signed_eq c z isa ρ

theorem raw_eq :
    letI := D
    (raw c).value (model false z) Fin.elim0 = c.test z := Proofs.raw_eq c z

theorem intended : c.test z Rat.num denominator = true := Proofs.intended c z

theorem criterion (a b : Rat → Int) :
    c.test z a b = true ↔
      if b c.input = 0 then (a c.input : Rat) * z = c.input
      else (a c.input : Rat) = c.input * (b c.input : Rat) :=
  Proofs.criterion c z a b

theorem counterexample : c.test z (fun _ => 0) (fun _ => 1) = false := Proofs.counterexample c z

theorem closed_eq (isa : Bool) :
    letI := D
    (closed isa c).value (model isa z) Fin.elim0 = true := Proofs.closed_eq c z isa

/-- Read both bindings in the order exported by the HOL4 kernel reader. -/
def readOpen (xs : Fields) :=
  read (table false) ["hol", "open", "lem_numAuxiliary", c.label] openTy xs

def exact? {a} (candidate : Closed F a) (decoded : Option (Closed F a)) :
    Option (PLift (decoded = some candidate)) :=
  match decoded with
  | none => none
  | some x => (Directives.Linker.sameSyntaxWith Ground.symbolEq x.erase candidate.erase).map
      (fun eq => ⟨congrArg some (Term.erase_injective eq.down)⟩)

end Native

structure Paired (d : Standard.Linked t ss) (c : Claim) (xs : Fields) where
  named : Shallow.NamedClaim d.development c.key
  source : Source.Reconstruction d c named
  read : (Subject.claim named).decode (Native.table (t == .isabelle)) xs =
    some (Native.closed (t == .isabelle) c)

def paired? (d : Standard.Linked t ss) (c : Claim) (xs : Fields) : Option (Paired d c xs) := do
  if h : (d.development.claim? c.key).isSome then
    let q := Shallow.namedClaim d.development c.key h
    let isa := t == .isabelle
    let some e := Native.exact? (Native.closed isa c) ((Subject.claim q).decode (Native.table isa) xs) | none
    let some s := Source.reconstruction? d c q | none
    return ⟨q, s, e.down⟩
  else none

variable {xs : Fields}

theorem Paired.observed (p : Paired d c xs) (z : Rat) :
    (Native.table (t == .isabelle)).truth? (Native.model (t == .isabelle) z) xs = some p.named.claim.run := by
  have e := p.read
  rw [Subject.decode, ((Subject.claim p.named).fields e).1, Option.bind_some] at e
  rw [ImportsTable.truth?, e]; exact congrArg some ((Native.closed_eq c z _).trans p.source.holds.symm)

variable {h : Standard.Linked .hol ss} {ys : Fields}

/-- Preserve the actual typed raw term, alongside the separately decoded substitution. -/
structure OpenPair (h : Standard.Linked .hol ss) (c : Claim) (xs ys : Fields) extends Paired h c xs where
  raw : Native.readOpen c ys = some (Native.raw c)

def openPair? (h : Standard.Linked .hol ss) (c : Claim) (xs ys : Fields) : Option (OpenPair h c xs ys) := do
  let some eq := Native.exact? (Native.raw c) (Native.readOpen c ys) | none
  let p ← paired? h c xs
  return ⟨p, eq.down⟩

/-- The full function on both free parameters, for every inverse of zero. -/
theorem OpenPair.function_eq (p : OpenPair h c xs ys) (z : Rat) :
    letI := Native.D
    (Native.readOpen c ys).map (fun u => u.value (Native.model false z) Fin.elim0) = some (c.test z) := by
  rw [p.raw]; exact congrArg some (Native.raw_eq c z)

theorem OpenPair.intended (p : OpenPair h c xs ys) (z : Rat) :
    c.test z Rat.num denominator = p.named.claim.run :=
  (Native.intended c z).trans p.source.holds.symm

theorem OpenPair.discrepancy (p : OpenPair h c xs ys) (z : Rat) :
    p.named.Holds ∧ ¬ ∀ a b, c.test z a b = true :=
  ⟨p.source.holds, fun all => Bool.noConfusion ((Native.counterexample c z).symm.trans (all _ _))⟩

end Silmaril.Logic.Lem.Library.Numbers.Emitted
