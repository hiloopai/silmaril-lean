module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Written

/-! # Install unique solutions of the ordinary typed equations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Supplied
open Core Reconstruction
open Elaboration (World Scope)
open Source.Written (decl)

/-- An opt-in alternative to the rule requiring first-argument descent. -/
def rules (t : Surface.Target) : Elaboration.Rules where
  target := t
  declaration v s d p after :=
    ∃ (w : World) (ts : Surface.Targets) (ps xs : List String) (S : Signature ps.length xs.length)
      (o : Origin w s ps xs S) (q : Implementation w o.bodies),
      w.frame = v ∧ d.val = .value (.recursive ts (List.ofFn o.binding)) ∧ Elaboration.selected t ts = true ∧
      p = {values := xs} ∧ after = (w.install (o.slots.primitives q)).frame

theorem included (t) : (Mutual.rules t).Included (rules t) := by
  refine ⟨rfl, fun _ _ _ _ _ _ _ _ h => h, ?_, fun _ _ _ _ _ _ _ _ _ h => h⟩
  rintro _ _ _ _ _ ⟨w, ts, ps, xs, S, o, q, hs⟩
  exact ⟨w, ts, ps, xs, S, o, q.implementation, hs⟩

variable {w : World} {s : Scope} {ps xs : List String} {S : Signature ps.length xs.length}
  (o : Origin w s ps xs S) (q : Implementation w o.bodies) {t : Surface.Target} {ts : Surface.Targets}
  (hr : w.rules = some (rules t))

def install {d : Surface.Decl} (shape : d.val = .value (.recursive ts (List.ofFn o.binding)))
    (sel : Elaboration.selected t ts = true) : Elaboration.Installation w s d {values := xs} :=
  ⟨_, .install w (o.slots.primitives q) (by simp [hr]),
    rules t, hr, w, ts, ps, xs, S, o, q, rfl, shape, sel, rfl, rfl⟩

inductive Contract (t : Surface.Target) : Whole.Contract where
  | group {w : World} {s : Scope} {ps xs : List String} {S : Signature ps.length xs.length}
      {span : Surface.Span} {ts : Surface.Targets} (o : Origin w s ps xs S) (q : Implementation w o.bodies)
      (hr : w.rules = some (rules t)) (sel : Elaboration.selected t ts = true) :
      Contract t (install (d := decl span ts (List.ofFn o.binding)) o q hr rfl sel).extension s
        (decl span ts (List.ofFn o.binding)) {values := xs} (Written.plan o)

def certified {span : Surface.Span} (sel : Elaboration.selected t ts = true) :
    Whole.Installation (Contract t) (install (d := decl span ts (List.ofFn o.binding)) o q hr rfl sel).extension s
      (decl span ts (List.ofFn o.binding)) {values := xs} :=
  ⟨Written.plan o, .group o q hr sel, Written.trees o⟩

/-- Each operand is exactly the original subtree used by the proof. -/
inductive Matches (t : Surface.Target) : Whole.Contract.Law (Contract t) where
  | group {w : World} {s : Scope} {ps xs : List String} {S : Signature ps.length xs.length}
      {span : Surface.Span} {ts : Surface.Targets} (o : Origin w s ps xs S) (q : Implementation w o.bodies)
      (hr : w.rules = some (rules t)) (sel : Elaboration.selected t ts = true) :
      Matches t (certified (span := span) o q hr sel)

/-- Transport the same trees to the actual declaration from the layout. -/
def atDeclaration {d : Surface.Decl} (shape : d.val = .value (.recursive ts (List.ofFn o.binding)))
    (sel : Elaboration.selected t ts = true) :
    {x : Whole.Installation (Contract t) (install o q hr shape sel).extension s d {values := xs} //
      Matches t x} := by
  obtain ⟨span, node⟩ := d
  cases shape
  exact ⟨certified (span := span) o q hr sel, .group o q hr sel⟩

def profile (t : Surface.Target) : Whole.Profile := { Whole.Profile.ordinary with install := Contract t }

def alignment (t : Surface.Target) : Whole.Alignment (profile t) :=
  ⟨Whole.Alignment.ordinary.code, Whole.Alignment.ordinary.ok, Matches t⟩

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Supplied
