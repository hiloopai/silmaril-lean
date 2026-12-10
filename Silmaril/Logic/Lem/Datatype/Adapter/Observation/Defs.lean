module

public import Silmaril.Logic.Lem.Datatype.Adapter.Expression.Record

/-! # Record observations in a linked runtime -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Adapter
open Core Elaboration

/-- A qualified identifier denotes a projection only if it has a visible
value prefix followed by at least one more component. -/
inductive Selection (ns : Namespace) (ls : List String) : Surface.ExprNode → Prop where
  | field {e p} : Selection ns ls (.field e p)
  | path {p q r} : FirstPrefix (valuePrefix ns ls) ⟨p.root, []⟩ p.rest q r →
      Selection ns ls (.ident p)

inductive RecordForm (ns : Namespace) (ls : List String) : Surface.ExprNode → Prop where
  | record {base fs} : RecordForm ns ls (.record base fs)
  | select {e} : Selection ns ls e → RecordForm ns ls e

/-- Inclusion allows a component to install its rule. Inversion also needs
to exclude competing meanings, but only for these record forms. -/
def GovernsRecords (P : Prepared) (r : Rules) : Prop :=
  ∀ w ns ps ls Γ e, RecordForm ns ls e → ∀ a t,
    ¬r.expression w ns ps ls Γ e a t ∧
    (∀ cs, r.step w ns ps ls Γ e a t cs → Step P w ns ps ls Γ e a t cs)

variable {ps ls : List String} {Γ : Ctx ps.length ls.length} {a : Ty ps.length}

/-- The result is characterized by all its projections. Every written
expression and the old record, if any, have lowerings in this same world. -/
def RecordValue (P : Prepared) (v : World) (ns : Namespace) (old : Option Surface.Expr)
    (fs : Fields) (t : Term v.frag Γ a) : Prop :=
  letI := v.types
  ∃ (R : Record P v.types ps.length) (eq : a = R.branch.self)
    (base : Option (Child v.frag Γ R.branch.self)) (xs : Inputs R ns fs base),
    old = base.map Prod.fst ∧ Runtime.Lowered v ns ps xs.children ∧
    ∀ δ ρ y, (eq ▸ t : Term v.frag Γ R.branch.self).eval v.runtime δ ρ = y ↔
      ∀ j, R.branch.project δ y j = (xs.slots j).meaning v.runtime δ ρ

/-- After any lexical splits, selection projects a named slot from the
actual lowered operand. The scope and term stay fixed through all splits. -/
def FieldValue (P : Prepared) (v : World) (ns : Namespace) (e : Surface.ExprNode)
    (t : Term v.frag Γ a) : Prop :=
  letI := v.types
  ∃ (R : Record P v.types ps.length) (j : R.branch.Slot) (eq : a = R.branch.arg j)
    (src : Surface.Expr) (p : Surface.Path) (u : Term v.frag Γ R.branch.self),
    Relation.ReflTransGen (Projects ns ls) e (.field src p) ∧ Projects.Terminal ns ls (.field src p) ∧
    fieldKey ns p = some (R.key j) ∧ Lowers v ns ps ls Γ src.val R.branch.self u.erase ∧
    ∀ δ ρ, (eq ▸ t : Term v.frag Γ (R.branch.arg j)).eval v.runtime δ ρ =
      R.branch.project δ (u.eval v.runtime δ ρ) j

end Silmaril.Logic.Lem.Datatype.Adapter
