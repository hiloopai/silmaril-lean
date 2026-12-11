module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Machine.Pairs

/-! # Comparison of a printed assertion with the exact named obligation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Machine
open Core Elaboration CrossTarget Observations
open Standard.VerifiedTargets.Emitted (Fields)
variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)
  (c : Linked.Certificate d) {a : Ty 0}

abbrev complement (u : Source d .bool) := Directives.Linker.beta ((Linked.complement d).term.app u)
theorem beta_eq (u : Source d a) : eval d (Directives.Linker.beta u) = eval d u := by
  let _ := D d; exact Directives.Linker.eval_beta (Observations.M d) Fin.elim0 _ u

inductive Paired (c : Linked.Certificate d) : Source d .bool → Prover d .bool → Type where
  | plain {s p} : OperandsMatch d c s p → Paired c s p
  | negated {s p} : OperandsMatch d c s p → Paired c (complement d s) ((embed d .neg).app p)

def flipped? (rd : Reader d) (q : Source d .bool) : (p : Prover d .bool) → Option (Paired d c q p)
  | .app (a := .bool) f p => do
    let ⟨e⟩ ← neg? d f
    let s ← Numbers.Emitted.Arithmetic.if? d q
    let ⟨h⟩ ← Reduction.same (complement d s.test) q
    let m ← pair? d c rd s.test p
    return e.symm ▸ h ▸ Paired.negated m
  | _ => none

def paired? (rd : Reader d) (q : Source d .bool) (p : Prover d .bool) : Option (Paired d c q p) := do
  if let some m := pair? d c rd q p then return .plain m
  flipped? d c rd q p

structure Match (k : String) (xs : Fields) where
  source : Shallow.NamedClaim d.development ["Machine_word", k]
  kind : source.claim.kind = .assertion
  printed : Prover d .bool
  fields : row d k printed = xs
  operands : Paired d c (Directives.Linker.beta source.claim.term) (reduced d printed)

def match? (rd : Reader d) (tab : Table d) (k : String) (xs : Fields) : Option (Match d c k xs) := do
  if h : (d.development.claim? ["Machine_word", k]).isSome then
    let s := Shallow.namedClaim d.development ["Machine_word", k] h
    match e : s.claim.kind with
    | .assertion =>
      let some p := decode d tab k xs | none
      let some m := paired? d c rd (Directives.Linker.beta s.claim.term) (reduced d p.val) | none
      return ⟨s, e, p.val, p.property, m⟩
    | _ => none
  else none

def Verified (k : String) (xs : Fields) : Prop :=
  ∃ m : Match d c k xs, m.source.claim.run = true

def check (rd : Reader d) (rows : List Fields) :
    Except String (PLift (Order.Ordered d "Machine_word" (Verified d c) rows)) := do
  if h : (d.development.obligations.map (·.key)).Nodup then
    let imports := table d c
    let one := fun k xs => do
      let some m := match? d c rd imports k xs | .error s!"unmatched Machine_word.{k}"
      let v := Observations.run d rd m.source.claim
      if ok : v.val = true then return (⟨m, v.property.symm.trans ok⟩ : PLift (Verified d c k xs))
      else .error s!"false Machine_word.{k}"
    let all ← Order.scan "Machine_word" one (Order.keys d "Machine_word") rows
    return ⟨h, all.down⟩
  else .error "nonunique obligation key"

end Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Machine
