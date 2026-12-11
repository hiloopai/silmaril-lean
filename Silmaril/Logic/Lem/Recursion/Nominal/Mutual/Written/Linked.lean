module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Recovery
import Silmaril.Proofs.Logic.Lem.Recursion.Nominal.Mutual.Written.Recovery

/-! # Original source equations for every member and every input -/

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written
open Core Elaboration
variable {P : Datatype.Adapter.Prepared} {r q : Elaboration.Rules} {t : Surface.Target}

theorem Owns.union (l : Owns P r) (h : Owns P q) (eq : r.target = q.target) :
    Owns P (r.union q eq) := Proofs.union l h eq

theorem Owns.self : Owns P (rules P t) :=
  fun _ _ _ _ _ _ _ _ => ⟨id, fun _ => id⟩

theorem Owns.adapter (p : Standard.Prepared t) : Owns p.groups ((rules p.groups t).union p.rules rfl) :=
  Owns.union .self (Proofs.standard p) rfl

theorem Owns.collect : Owns P (Collect.rules P t) := by
  intro _ _ _ _ _ _ _ ne
  exact ⟨fun ⟨_, eq, _⟩ => ne (congrArg Publication.schemeKeys eq), fun _ h => h.elim⟩

theorem Owns.predicate : Owns P (Predicate.rules P t) := by
  intro _ _ _ _ _ _ _ ne
  exact ⟨fun ⟨_, eq, _⟩ => ne (congrArg Publication.schemeKeys eq), fun _ h => h.elim⟩

variable {D : TypeModel} {fs : List Surface.File} {dev : DevelopmentWith r D fs}
    {k : Elaboration.Key} {l : Mutual.Site dev k}

/-- Public resolution and a checked job suffice. No condition on the
values of the client or on successful re-elaboration of a body. -/
theorem linked (l : Mutual.Site dev k) (owner : Owns P r) : Nonempty (Solution l P) :=
  Proofs.linked l owner

theorem Solution.typed (u : Solution l P) :
    Typed u.group.layout.rows (Reconstruction.Expression.registered u.group.before.lookup) (Labels.Form l.scope.visible) :=
  u.trees.typed

theorem Solution.satisfies (u : Solution l P) (δ : TyEnv 0) :
    Equations u.trees u.group.before.runtime δ (Labels.meaning δ) u.group.realization
      (table δ (dev.world.runtimeAt u.group.exports.same) u.group.exports.symbol) :=
  (u.exact δ _).mpr rfl

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written
