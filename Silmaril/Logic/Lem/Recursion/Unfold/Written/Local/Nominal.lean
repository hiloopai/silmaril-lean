module

public import Silmaril.Logic.Lem.Recursion.Unfold.Written.Local.Read
public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Adapter
public import Silmaril.Logic.Lem.Recursion.Nominal.Collect.Adapter
public import Silmaril.Logic.Lem.Recursion.Nominal.Predicate.Adapter

/-! # Distinguishing ordinary recursion from nominal traversals -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Unfold.Written.Local
open Elaboration Nominal
variable {P : Datatype.Adapter.Prepared} {t : Surface.Target} {s : Scope} {d : Surface.DeclNode}

def annotatedUnary : Surface.DeclNode → Bool
  | .value (.recursive _ [⟨.function _ [_], some _, _⟩]) => true
  | _ => false

theorem collector {prog n} (h : Collect.Site t s prog n d) : annotatedUnary d := by cases h; rfl

theorem predicate {prog n} (h : Predicate.Site t s prog n d) : annotatedUnary d := by cases h; rfl

theorem keys (x : Mutual.Layout P t s d) : x.publication.schemeKeys ≠ [] := by
  intro eq
  have bad := congrArg List.length eq
  simp only [Mutual.Layout.publication, List.length_ofFn, List.length_nil] at bad
  exact Nat.ne_of_gt (Nat.zero_lt_of_lt x.family.subject.root.isLt) bad

namespace Selector

def collect : Selector (Collect.rules P t) := fun _ _ _ ts bs _ _ =>
  if h : annotatedUnary (.value (.recursive ts bs)) then none
  else some ⟨fun ⟨x, _⟩ => (h (collector x.site)).elim, fun _ a => a.elim⟩

def predicate : Selector (Predicate.rules P t) := fun _ _ _ ts bs _ _ =>
  if h : annotatedUnary (.value (.recursive ts bs)) then none
  else some ⟨fun ⟨x, _⟩ => (h (Local.predicate x.site)).elim, fun _ a => a.elim⟩

def written {want} : Selector (Mutual.Written.rules P t want) := fun _ _ _ _ _ p _ =>
  if h : p.schemeKeys = [] then
    some ⟨False.elim, fun _ ⟨x, _, _, eq, _⟩ => (keys x (eq ▸ h)).elim⟩
  else none

def nominal (p : Lem.Standard.Prepared t) (want : Elaboration.Key → Bool := fun _ => true) :
    Selector ((Predicate.rules p.groups t).union ((Collect.rules p.groups t).union
      ((Mutual.Written.rules p.groups t want).union p.rules rfl) rfl) rfl) :=
  predicate.union (collect.union (written.union (global (.standard p)) rfl) rfl) rfl

end Selector
end Silmaril.Logic.Lem.Recursion.Unfold.Written.Local
