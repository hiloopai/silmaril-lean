module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Split.Defs
import Silmaril.Proofs.Logic.Lem.Library.Collections.Client.Schemas.Finite.Split.Sound

/-! # Polymorphic pair comparison and the two orders of the split results -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Split
open Core Elaboration Literals Equations Enumeration Comprehension
open Standard.VerifiedTargets.Emitted.Comparison (match?)

variable {w : World}

def methods? (w : World) : Option ((l : Less w) × Greater l) := do
  let l ← match? ["Basic_classes","pairLess"] (less w)
  return ⟨l, ← match? ["Basic_classes","pairGreater"] (greater l)⟩

/-- The three component tests suffice for lexicographic order.
The second carrier can have an arbitrary strict relation. -/
theorem lex_iff {α β : Type} [PartialOrder α] [LT β] (lt le : α → α → Bool) (r : β → β → Bool)
    (a : ∀ x y, lt x y = true ↔ x < y) (b : ∀ x y, le x y = true ↔ x ≤ y)
    (c : ∀ x y, r x y = true ↔ x < y) (x y : α × β) :
    lex lt le r x y = true ↔ x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2 :=
  Proofs.lex_iff lt le r a b c x y

variable (on : w.rules.isSome)

section
variable (δ : TyEnv 2) (A : @Val _ w.types δ (ord left)) (B : @Val _ w.types δ (ord right))
  (x y : @Val _ w.types δ both)
include on

theorem less_eq (l : Less w) :
    w.runtime _ l.sym δ A B x y = lex A.2.1 A.2.2.1 B.2.1 x y :=
  Proofs.less_eq on δ A B x y l

theorem greater_eq {l : Less w} (g : Greater l) :
    w.runtime _ g.sym δ A B x y = lex A.2.1 A.2.2.1 B.2.1 y x :=
  Proofs.greater_eq on δ A B x y g

end

variable {L : LogicLib w} {k : Codec w} {Q : Full w} {F : Filter L k Q}
  (δ : TyEnv 1) (z : Bool) (D : @Val _ w.types δ (ord Var)) (p : (δ 0).carrier) (s : @Val _ w.types δ Pred)
variable (h : Carriers w.types)
include on

/-- No order laws or finiteness hypotheses. The first filter
tests the greater-than field with the pivot on the left. -/
theorem split_spec (u : Checked F) :
    let v := w.runtime _ u.sym δ z D p s
    h.elts δ Var v.1 = {x ∈ h.elts δ Var s | D.2.2.2.1 p x = true} ∧
    h.elts δ Var v.2 = {x ∈ h.elts δ Var s | D.2.1 p x = true} :=
  Proofs.split_spec on δ z D p s h u

/-- `splitMember` exchanges the two sides of `split` for every input,
independently of order laws and of the interpretation of membership. -/
theorem member_reverses (u : Checked F) {m : Symbol w .member} (v : CheckedMember F m) :
    let sides := w.runtime _ u.sym δ z D p s
    w.runtime _ v.sym δ z D p s = (sides.2, w.runtime _ m.sym δ z p s, sides.1) := by
  erw [Proofs.split_eq on, Proofs.member_eq on]

/-- The original membership variant reverses the two sides.
The imported membership symbol determines the middle result. -/
theorem member_spec {A} (g : Carriers A) {m : Symbol w .member} (ok : Realized .member (Schemas.member g) w.frame)
    (u : CheckedMember F m) :
    let v := w.runtime _ u.sym δ z D p s
    h.elts δ Var v.1 = {x ∈ h.elts δ Var s | D.2.1 p x = true} ∧
    (v.2.1 = true ↔ p ∈ h.elts δ Var s) ∧
    h.elts δ Var v.2.2 = {x ∈ h.elts δ Var s | D.2.2.2.1 p x = true} :=
  Proofs.member_spec on δ z D p s h g ok u

omit on

/-- Recover both sides and the membership law from the same final world. -/
def variants? {t r fs} {p : Standard.Prepared t} (b : DevelopmentWith r p.types fs)
    (part : Component p.rules r p.types) (imports : Imports p b) : Option (Variants b part) := do
  let Q ← full? b.world ["Set","filter"]
  let F ← match? ["Set","filter"] (filtering (logic p b) (codec p b part) Q)
  let m ← symbol? b.world .member
  let u ← match? ["Set","split"] (split F)
  let v ← match? ["Set","splitMember"] (splitMember F m)
  if hit : b.files.jobs.any (installs .member) then
    return ⟨Q, F, m, u, v, Laws.member_import b imports hit⟩
  else none

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Split
