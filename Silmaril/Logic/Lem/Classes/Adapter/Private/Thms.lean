module

public import Silmaril.Logic.Lem.Classes.Adapter.Thms
public import Silmaril.Logic.Lem.ToHOL.Defs
import Silmaril.Proofs.Logic.Lem.Classes.Adapter.Private

/-! # Prerequisites of inactive instance bodies -/

public section
namespace Silmaril.Logic.Lem.Classes.Adapter
open Core
open Elaboration (Namespace Key World Component)

variable {w : World} {ctx : Context} {ns : Namespace} {k : Key} {s : Scheme} {q : Qualified}

private theorem typeOnly_added (log : List Note) (k : Key) (q : Qualified) (ns : Namespace) :
    (inventory (.typeOnly k q :: log) ns).context.typeOnly.lookup k = some q := by
  simp [inventory, Inventory.visible, Inventory.add]

/-- Writing a checked private profile changes no callable schemes.
Visibility of the canonical name is still determined by the namespace. -/
theorem typeOnly_note {t r D} (cls : Component (rules t) r D) (hr : w.rules = some r)
    (k : Key) (q : Qualified) (ns : Namespace) :
    let v := w.prepend (cls.note hr (.typeOnly k q))
    (inventory (cls.readNotes (w := v) hr) ns).context.typeOnly.lookup k = some q ∧
      v.lookup = w.lookup ∧ v.familyAt = w.familyAt := by
  dsimp only
  erw [cls.read_note]
  exact ⟨typeOnly_added _ k q ns, rfl, rfl⟩

theorem Context.privateSpec_iff : ctx.privateSpec ns k s = some q ↔ PrivateSpec ctx ns k s q :=
  Proofs.privateSpec_iff

/-- Only the registered, nonempty prefix can justify a constrained
source use. A plain signature, even of the same type, cannot do so. -/
theorem PrivateSpec.frozen (h : PrivateSpec ctx ns k s q) (nonempty : constraintCount? k ns ≠ some 0) :
    ctx.typeOnly.lookup k = some q ∧ q.plain = s ∧ q.Valid ∧ q.needs ≠ [] := by
  cases h with
  | plain hp _ => exact (nonempty hp).elim
  | qualified q _ hn h he hv => exact ⟨h, he, hv, hn⟩

/-- Exact lookup in the checking signature at a canonical type-only key. -/
theorem Context.private_symbol (hidden : ctx.inactive.lookup k = none) (absent : ctx.names w k = none)
    (origin : ns.unavailable k = some s) {g : Elaboration.Entry (source (w.frag.sum privateNames))} :
    (ctx.checkView w ns ns.unavailable).lookup k = some g ↔
      ∃ q, PrivateSpec ctx ns k s q ∧ g = ⟨q.plain, Symbol.qualified q (.inr k)⟩ :=
  Proofs.private_symbol hidden absent origin

variable {F : Fragment} {B : Backend F} {a : Ty q.plain.arity} {t : Term (source F) Fin.elim0 a}

/-- Every occurrence, including inside applications and lambdas, has
selected evidence at the actual substitution. The instance prefix
supplies every abstract leaf of that evidence. -/
theorem Inserts.prerequisites {u} (h : Inserts B q t u) {ref} (hr : ref ∈ ToHOL.refs t) (i) :
    ∃ p : Evidence F ((Symbol.signature ref.sym).goals ref.args i),
      Selected B.instances p ∧ p.requirements ⊆ q.needs :=
  Proofs.insertion_needs h hr i

/-- At a bare parameter a default cannot replace the required local dictionary. -/
theorem Inserts.parameter {u} (h : Inserts B q t u) {ref} (hr : ref ∈ ToHOL.refs t) (i)
    (r : Requirement q.plain.arity) (he : (Symbol.signature ref.sym).goals ref.args i = r.goal) :
    r ∈ q.needs :=
  Proofs.insertion_param h hr i r he

/-- An accepted inactive field has a source typing covering all
specialized parameter constraints, even at non-executable references. -/
theorem InactiveField.parameters {unavailable inst backend j} (h : InactiveField w ctx ns unavailable inst backend j) :
    let r := inst.profile
    ∃ t : Term (source (w.frag.sum privateNames)) Fin.elim0 (r.cls.field r.spec.plain.body j),
      TypedAt (ctx.checkView w ns unavailable) (ctx.inactiveScope ns) inst.params (inst.bodies j).val _ t ∧
      ∀ ref ∈ ToHOL.refs t, ∀ i (p : Requirement r.spec.plain.arity),
        (Symbol.signature ref.sym).goals ref.args i = p.goal → p ∈ r.spec.needs := by
  obtain ⟨t, _, ht, hu⟩ := h
  exact ⟨t, ht, fun _ hr i p he => hu.parameter hr i p he⟩

/-- Invert a source method forwarding to a type-only symbol. Its body
and every requirement share the substitution determined by the use. -/
theorem InactiveField.forward {inst backend j p}
    (h : InactiveField w ctx ns ns.unavailable inst backend j) (rhs : (inst.bodies j).val = .ident p)
    (name : (ctx.inactiveScope ns).Resolves (Elaboration.components p) k)
    (hidden : ctx.inactive.lookup k = none) (absent : ctx.names w k = none)
    (origin : ns.unavailable k = some s) :
    let r := inst.profile
    ∃ q, PrivateSpec ctx ns k s q ∧ ∃ σ : Fin q.plain.arity → Ty r.spec.plain.arity,
      q.plain.body.subst σ = r.cls.field r.spec.plain.body j ∧
      (∀ i, ∃ e : Evidence (w.frag.sum privateNames) (q.goals σ i),
        Selected (backend.instances.map (Entry.map Hom.left)) e ∧ e.requirements ⊆ r.spec.needs) ∧
      (∀ i (z : Requirement r.spec.plain.arity), q.goals σ i = z.goal → z ∈ r.spec.needs) :=
  Proofs.forward h rhs name hidden absent origin

end Silmaril.Logic.Lem.Classes.Adapter
