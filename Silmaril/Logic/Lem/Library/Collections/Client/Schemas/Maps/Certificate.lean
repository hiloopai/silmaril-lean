module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Observations

/-! # Signed certificates for actual named collection sentences -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps
open Core Elaboration Literals
variable {w : World} (i : Input w)

structure Decision (w : World) where
  sentence : Sentence w.frag
  result : Bool
  correct : sentence.holds (Development.runtime w) ↔ result = true

def decided (v : Atom i .bool) : Decision w :=
  ⟨formula v.term, v.out, ((transfer i.same _).trans (closed i.model _)).trans
    (congrArg (fun x : Bool => x = true) v.law).to_iff⟩

def finite? (ks : List Nat) (fold? : Option (Fold w)) (orig u : Raw w) : Option (Atom i .bool) :=
  let read := table? i ks fold? 12
  withNegation i (fun x => reject? i x <|> mapEq? i read x <|> member? i ks read x <|>
    size? i ks read x <|> view? i ks read orig x) 2 u

variable {t : Surface.Target} {ss : Sources} (d : Standard.Linked t ss)

/-- A negative result is a refutation. Failure to obtain a certificate
is represented by none and carries no logical information. -/
structure Certificate (key : Key) where
  goal : Shallow.NamedObligation d.development key
  result : Bool
  correct : goal.Holds ↔ result = true

abbrev Reader (w : World) := Sentence w.frag → Sentence w.frag → Option (Decision w)

def certify? (read : Reader d.development.world) (key : Key) : Option (Certificate d key) := do
  let b := d.development
  if h : (b.obligation? key).isSome then
    let q := Shallow.namedObligation b key h
    let s := q.claim.sentence
    let u := {s with body := expand b.world t s.body}
    let some a := read s u | none
    let some ⟨eq⟩ := matches? b.world u a.sentence | none
    return ⟨q, a.result, (expanded t s).symm.trans ((eq _).trans a.correct)⟩
  else none

open Development
variable {d} {key : Key} (q : Certificate d key)

/-- The sign also characterizes the original typed body before subsequent imports. -/
theorem Certificate.atOrigin :
    q.goal.claim.body.sentence.holds (runtime q.goal.claim.origin) ↔ q.result = true :=
  (obligation_origin q.goal.claim).symm.trans q.correct

/-- Internal HOL4 translation, including the converse for negative conclusions. -/
theorem Certificate.hol4 (V : HOL4.FromLem.Family.Supply) :
    ((hol4 V).I.obj (adapted d.development)).Entails ∅
      (HOL4.FromLem.Family.sentence V q.goal.claim.sentence) ↔ q.result = true :=
  (obligation_target_iff _ ((toHOL4 V).ρ.app _) (hol4_expansive V _)).symm.trans q.correct

theorem Certificate.isabelle :
    (isabelle.I.obj (adapted d.development)).Entails ∅
      (ToIsabelle.translate q.goal.claim.sentence) ↔ q.result = true :=
  (obligation_target_iff _ (toIsabelle.ρ.app _) (isabelle_expansive _)).symm.trans q.correct

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps
