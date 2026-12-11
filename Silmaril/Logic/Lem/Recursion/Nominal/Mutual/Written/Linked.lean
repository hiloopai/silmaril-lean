module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Recovery
import Silmaril.Proofs.Logic.Lem.Recursion.Nominal.Mutual.Written.Recovery

/-! # Original source equations for every member and every input -/

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written
open Core Elaboration
variable {P : Datatype.Adapter.Prepared} {r q : Elaboration.Rules} {t : Surface.Target} {want : Elaboration.Key → Bool}

/-- Locate an original arm or a split binding with its trailing binders. -/
theorem origin {a : Family} {s bs} (rows : Rows a s bs) (i : a.Id) (c : a.G.Tag i) :
    ∃ j : Fin bs.length, RHSAt (a.fn i) (bs.get j) (rows.rhs i c) :=
  Proofs.origin rows i c

theorem Owns.union (l : Owns P r want) (h : Owns P q want) (eq : r.target = q.target) :
    Owns P (r.union q eq) want := Proofs.union l h eq

theorem Owns.self : Owns P (rules P t want) want :=
  fun _ _ _ _ _ _ _ _ => ⟨id, fun _ => id⟩

theorem Owns.adapterFor (p : Standard.Prepared t) (want : Elaboration.Key → Bool) :
    Owns p.groups ((rules p.groups t want).union p.rules rfl) want :=
  Owns.union .self (Proofs.standard p) rfl

theorem Owns.adapter (p : Standard.Prepared t) : Owns p.groups ((rules p.groups t).union p.rules rfl) :=
  Owns.adapterFor p _

theorem Owns.collect : Owns P (Collect.rules P t) want := by
  intro _ _ _ _ _ _ _ ne
  exact ⟨fun ⟨_, eq, _⟩ => ne (congrArg Publication.schemeKeys eq), fun _ h => h.elim⟩

theorem Owns.predicate : Owns P (Predicate.rules P t) want := by
  intro _ _ _ _ _ _ _ ne
  exact ⟨fun ⟨_, eq, _⟩ => ne (congrArg Publication.schemeKeys eq), fun _ h => h.elim⟩

variable {D : TypeModel} {fs : List Surface.File} {dev : DevelopmentWith r D fs}
    {k : Elaboration.Key} {l : Mutual.Site dev k}

/-- A selective adapter requires evidence for the requested public key. -/
theorem linkedAt (l : Mutual.Site dev k) (owner : Owns P r want) (selected : want k) : Nonempty (Solution l P) :=
  Proofs.linked l owner selected

/-- Public resolution and a checked job suffice. No condition on the
values of the client or on successful re-elaboration of a body. -/
theorem linked (l : Mutual.Site dev k) (owner : Owns P r) : Nonempty (Solution l P) :=
  linkedAt l owner rfl

theorem Solution.typed (u : Solution l P) :
    Typed u.group.layout.rows (Reconstruction.Expression.registered u.group.before.lookup) (Labels.Form l.scope.visible) :=
  u.trees.typed

theorem Solution.satisfies (u : Solution l P) (δ : TyEnv 0) :
    Equations u.trees u.group.before.runtime δ (Labels.meaning δ) u.group.realization
      (table δ (dev.world.runtimeAt u.group.exports.same) u.group.exports.symbol) :=
  (u.exact δ _).mpr rfl

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written
