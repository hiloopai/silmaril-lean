module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals.Values
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Emitted.Reals.Source

/-! # Inspect actual source operands without executing the real carrier -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals
open Core Standard.VerifiedTargets

variable {t ss} (d : Standard.Linked t ss) (bs : Inputs d)

/-- Retain the primitives with installation equations. In particular,
expand the source fraction, predecessor and integer square root bodies. -/
def retain (k : Elaboration.Key) : Bool := prims.any fun p => k == ["Num",p.name]

theorem source_unfold {a} (keep : Selection) (u : Closed d.development.world.frag a) :
    source d (unfoldTerm d.development.files.extension keep u) = source d u :=
  Proofs.expand_eq keep u

def inspectSource {a} (u : Closed d.development.world.frag a) : Obs d u :=
  let v := unfoldTerm d.development.files.extension retain u
  let I := fun r => (inputs d bs r).val
  ⟨inspectTerm I v (fun i => i.elim0), by
    rw [← source_unfold d retain u]
    exact inspect_valid (M := d.development.world.runtimeAt (types d)) (fun r => (inputs d bs r).property) v⟩

def rat? (u : Closed d.development.world.frag R) :
    Option {q : Rat // HEq (source d u) (q : ℝ)} :=
  let x := inspectSource d bs u
  match e : (x.val : Option Exact) with
  | some (.rat q) => some ⟨q,x.property _ e⟩
  | _ => none

def int? (u : Closed d.development.world.frag Z) : Option {i : Int // HEq (source d u) i} :=
  let x := inspectSource d bs u
  match e : (x.val : Option Int) with
  | some i => some ⟨i,x.property _ e⟩
  | _ => none

variable {key} (q : Shallow.NamedClaim d.development key)

abbrev Result := {p : Predicate // q.claim.run = p.run}

def sourceEq? : Option (Result d q) := do
  if let some s := Source.equality? d q R then
    let l ← rat? d bs s.args.lhs
    let r ← rat? d bs s.args.rhs
    return ⟨.eqRat l.val r.val, by exact Proofs.real_eq s l.property r.property⟩
  let s ← Source.equality? d q Z
  let l ← int? d bs s.args.lhs
  let r ← int? d bs s.args.rhs
  return ⟨.eqInt l.val r.val, by exact Proofs.int_eq s l.property r.property⟩

def sourceOrder? (neg : Bool) : Option (Result d q) := do
  let ⟨v,e⟩ ← Arithmetic.sourceBody? d neg (Directives.Linker.beta q.claim.term)
  let x := inspectSource d bs v
  match h : (x.val : Option Predicate) with
  | some p =>
    guard p.comparison
    return ⟨if neg then .not p else p, by exact Proofs.source_pred e (x.property _ h)⟩
  | none => none

def sourcePredicate? : Option (Result d q) :=
  sourceEq? d bs q <|> sourceOrder? d bs q true <|> sourceOrder? d bs q false

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Reals
