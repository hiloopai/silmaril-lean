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

theorem covers {a : Family} {s bs} (rows : Rows a s bs) (j : Fin bs.length) : Covers rows j :=
  Proofs.covers rows j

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

namespace Solution
variable (u : Solution l P)

theorem typed : Typed u.group.layout.rows (Reconstruction.Expression.registered u.group.before.lookup) u.source.forms :=
  u.source.trees.typed

/-- Every written expression belongs to the declaration at the public site. -/
theorem origin (i : u.group.layout.family.Id) (c : u.group.layout.family.G.Tag i) :
    ∃ j : Fin l.bs.length, RHSAt (u.group.layout.family.fn i) (l.bs.get j) (u.group.layout.rows.rhs i c) := by
  obtain ⟨_, eq, _⟩ := u.group.layout.site
  have bs := (Surface.ValueDef.recursive.inj (Surface.DeclNode.value.inj eq)).2
  exact (congrArg (fun b => ∃ j : Fin b.length, RHSAt _ (b.get j) (u.group.layout.rows.rhs i c)) bs).mpr (Written.origin _ i c)

variable (δ : TyEnv 0)

/-- The equations use the original syntax. Their unique solution is
the whole family visible through the public names in the final runtime. -/
theorem exact (f : u.group.layout.family.Table (I := u.group.before.types) δ) :
    Equations u.source.trees u.group.before.runtime δ (u.source.meaning δ) u.group.realization f ↔
      f = table δ (dev.world.runtimeAt u.group.exports.same) u.group.exports.symbol := by
  erw [u.group.exports.unique δ]
  exact u.source.equations_iff u.group.realization δ f

/-- Globals may equivalently be read in the final world along the
embedding of the declaring world. Pattern and dictionary selection
still use the original lexical scope. -/
theorem final_iff (f : u.group.layout.family.Table (I := u.group.before.types) δ) :
    let M := dev.world.runtimeAt u.group.exports.same
    Equations u.source.trees (@Model.reduct u.group.before.types _ _ u.group.extension.hom M) δ
      (u.source.meaning δ) u.group.realization f ↔ f = table δ M u.group.exports.symbol := by
  dsimp only
  erw [u.group.extension.runtime_reduct]
  exact u.exact δ f

theorem satisfies :
    Equations u.source.trees u.group.before.runtime δ (u.source.meaning δ) u.group.realization
      (table δ (dev.world.runtimeAt u.group.exports.same) u.group.exports.symbol) :=
  (u.exact δ _).mpr rfl

/-- An induction step on the original expressions. Its hypotheses range
over the children in all recursive fields and all changed arguments. -/
theorem inductionOn
    (Q : (i : u.group.layout.family.Id) → @Val _ u.group.before.types δ (u.group.layout.family.self i) →
      u.group.layout.family.R (I := u.group.before.types) δ i → Prop)
    (step : ∀ i c xs (f : u.group.layout.family.Table (I := u.group.before.types) δ),
      (∀ j, Datatype.Field.All Fin.elim0 δ (fun k y => Q k y (f k y))
        (u.group.layout.family.G.field i c j) (xs j)) →
      Q i (u.group.realization.make Fin.elim0 δ i c xs)
        (u.source.trees.rhs u.group.before.runtime δ (u.source.meaning δ) u.group.realization f i c xs)) :
    ∀ i x, Q i x (table δ (dev.world.runtimeAt u.group.exports.same) u.group.exports.symbol i x) := by
  apply u.group.exports.inductionOn δ Q
  intro i c xs f ih
  exact funext (u.source.evaluate u.group.realization δ f i c xs) ▸ step i c xs f ih

end Solution
end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written
