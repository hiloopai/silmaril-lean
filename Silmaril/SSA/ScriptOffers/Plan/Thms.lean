module

public import Silmaril.SSA.ScriptOffers.Plan.Defs
public import Silmaril.SSA.ScriptOffers.Continue.Thms
public import Silmaril.SSA.ScriptOffers.Delayed.Thms
import Silmaril.Proofs.SSA.ScriptOffers.Plan

/-! A T5 plan extracted from compatible source contacts. -/

public section

namespace SSA.Designated.SC.Std.ScriptOffers

open Nom Pool SepAlg ScriptLimit _root_.SSA.ScriptOffers
open _root_.SSA.Designated.Ref.RunLimit (Square)
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {X Y Z : Type} [Nominal A X] [Nominal A Y] [Nominal A Z]

variable {E : Pool.Env A (Heap A) (thr A).Fml Y} [MulAction (FinPerm A) E.Q]
  {Q : Set (Y × Owned A)} {J : Set (X × Owned A)} {J' : Set (Z × Owned A)} {sc : Finset A}
  {c : X → (thr A).Tr (Y ⊕ X)} {d : Z → (thr A).Tr (Y ⊕ Z)} {τ : X → Z}

variable {v : Site E X} {n : ℕ} (sq : Square (poolEqRuns A) Q J J' sc c d τ)

include sq in
/-- By D4 and delayed extraction, it suffices to check exposure at
arbitrarily large batch lengths. The infinite set can depend on the site
and the length. Only delayed traces respecting this bound are tested. -/
theorem contacts_of_late (late : ∀ v : Site E X, Entry sc J d τ v → Pending c v →
    ∀ n, ∃ m ≥ n, ∃ U : Set A, U.Infinite ∧ ∀ r : Batch v c m, r.delayed →
      (∀ i, (↑(r.xs i).1 : Set A) ⊆ ↑v.names ∪ U) → r.exposed τ) :
    Contacts E sc J c d τ :=
  Proofs.contacts_of_late sq late

include sq in
/-- Parameters, the projected value and the returned part are
already visible at a feedback. -/
theorem Batch.exposed_of_support (r : Batch v c n) (e : Entry sc J d τ v)
    (hc : ∀ x p, (x, p) ∈ J → Supports (↑(sc ∪ supp (τ x) ∪ supp p) : Set A) (Tree.dagger c x)) :
    r.exposed τ :=
  Proofs.Batch.exposed_of_support sq r e hc

include sq in
/-- A sufficient static test on the *source tree*. The returned
part also reveals names. No support bound on the input is required. -/
theorem contacts_of_support
    (hc : ∀ x p, (x, p) ∈ J → Supports (↑(sc ∪ supp (τ x) ∪ supp p) : Set A) (Tree.dagger c x)) :
    Contacts E sc J c d τ :=
  Proofs.contacts_of_support sq hc

include sq in
/-- A delayed exposed trace supplies the actual offer and discharges
the progress condition for every reply to it. -/
theorem Batch.advance (r : Batch v c n) (e : Entry sc J d τ v)
    (sound : Sound (model A).Mt (thr A).sem E (v.names, v.pool, v.state))
    (mark : r.delayed) (pub : r.exposed τ) (i : ℕ) :
    ∃ w : Query v Z, w.word = r.script τ ∧ w.rounds = n ∧ w.offered c τ ∧
      ∀ a : Reply w d τ, a.advances J (fun _ => True) (fun _ => Pending c) i :=
  Proofs.Batch.advance sq r e sound mark pub i

include sq in
/-- Each renewal pays for an actual outside mark; no interleaving
or finiteness assumption is made on the children. -/
theorem Contacts.plan (h : Contacts E sc J c d τ) :
    Plan (E := E) sc J c d τ (fun _ => True) (fun _ => Pending c) :=
  Proofs.Contacts.plan sq h

end SSA.Designated.SC.Std.ScriptOffers
