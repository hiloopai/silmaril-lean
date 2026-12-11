module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Generated.Linked.Defs
public import Silmaril.Logic.HOL4.FromLem.Datatype.Recursion.Thms
import Silmaril.Proofs.Logic.HOL4.FromLem.Datatype.Generated.Linked

@[expose] public section

/-! # Qualification and interpretation of a regular group in a Standard link -/

namespace Silmaril.Logic.HOL4.FromLem.Datatype.Generated

open Lem
open Lem.Datatype.Adapter (anchor Schema)
open Lem.Standard.Variant (Exported)
open Recursion

variable {O : TypeOps} {B : Library O} {S : Signature O} {p : Mapping.Plan}
  {k : Schema} {thy us old} {w : Elaboration.World}

/-- A successful fresh introduction has no unused routes. Each points
back to exactly the member and tag with that canonical source key. -/
theorem Introduction.covers {H : Lem.Datatype.Header} {ν} {G : Lem.Datatype.Group H}
    (g : Introduction G ν B thy us old p S) {r : Mapping.Route} (mem : r ∈ p.val) :
    ∃ i c x, (g.bindings i c).route = r ∧
      (G.body i).constructorName c = some x ∧ r.source = H.modulePath ++ [x] :=
  Proofs.Logic.HOL4.FromLem.Datatype.Generated.covers g mem

/-- On a regular exported group the named translation can use the
actual final world. No per-symbol link assumptions remain. -/
theorem Introduction.mapped (g : Introduction k.group anchor B thy us old p S)
    (E : Exported w k) (size : k.header.lengths = 0)
    (N : Model g.target) (a : Agrees g.bindings.link
      (@Core.Model.reduct w.types _ _ (includeCtors k.group anchor) E.layout.model) N) :
    letI := w.types
    Agrees (Mapping.link p w B g.target) (w.runtime.reduct (Mapping.forget p w B g.target)) N :=
  Proofs.Logic.HOL4.FromLem.Datatype.Generated.mapped E size g N a

/-- Conversely, agreement on the linked constructor declarations
recovers every implementation clause, including nullary constructors. -/
theorem Introduction.implements (g : Introduction k.group anchor B thy us old p S)
    (E : Exported w k) (size : k.header.lengths = 0) (N : Model g.target)
    (a : letI := w.types
      Agrees (Mapping.link p w B g.target) (w.runtime.reduct (Mapping.forget p w B g.target)) N) :
    ∀ σ, Implements g.bindings E.layout N σ :=
  Proofs.Logic.HOL4.FromLem.Datatype.Generated.implements E size g N a

namespace Published

variable {ss : Elaboration.Sources} {d : Lem.Standard.Linked .hol ss}
  (q : Published d k B thy old p S)

include q in
/-- The shared lookup identifies a parsed declaration at the original lexical path. -/
theorem origin :
    ∃ ds, Elaboration.InSources d.source.inputs k.header.modulePath (.types ds) ∧
      (Lem.Datatype.Source.inductives ds).map (·.name.val) = k.header.names ∧
      Lem.Datatype.Adapter.Declared d.prepared.groups d.development.world k.header.modulePath ds :=
  Proofs.Logic.HOL4.FromLem.Datatype.Generated.origin q

/-- Each parent interpreting the linked types expands without changing
any of its declarations. The two links share one interpretation. -/
theorem expands (M : Model S) (std : @Standard O d.development.world.types B M.families) :
    letI := d.development.world.types
    ∃ N : Model q.intro.target, N.reduct q.intro.inclusion = M ∧
      (∀ σ, Implements q.intro.bindings q.exported.layout N σ) ∧
      Agrees (Mapping.link p d.development.world B q.intro.target)
        (d.development.world.runtime.reduct (Mapping.forget p d.development.world B q.intro.target)) N := by
  obtain ⟨N, e, law⟩ := q.intro.expands M std q.exported.layout
  exact ⟨N, e, fun σ => implements_of_agrees _ _ _ σ law,
    q.intro.mapped q.exported q.lengthFree N law⟩

/-- Satisfaction at an actual substitution for any term annotated by
this constructor plan. The instance laws follow for the expansion above. -/
theorem named_iff (N : Model q.intro.target) (std : @Standard O d.development.world.types B N.families)
    (ok : ∀ τ, Implements q.intro.bindings q.exported.layout N τ)
    {n m} {Γ : Core.Ctx n m} {t : Core.Term d.development.world.frag Γ .bool}
    (u : Mapping.Annotated p B q.intro.target t) (σ : Fin n → Ty O 0) :
    letI := d.development.world.types
    (room q.intro.target).Sat (.mk N) (assertion (Mapping.link p _ B q.intro.target) u.val.close σ) ↔
      ∀ ρ, t.eval d.development.world.runtime (params N.families σ) ρ = true := by
  let _ := d.development.world.types
  have a := q.intro.mapped q.exported q.lengthFree N (by rintro _ ⟨i, c⟩ τ; exact ok τ i c)
  exact Mapping.sat _ _ _ u std (a.uses σ u.val)

/-- The distinct unnamed operations installed for pattern lowering. -/
def operations : @Pattern.Includes d.development.world.types _ _
    d.development.world.runtime q.exported.layout.model :=
  Elaboration.includeThrough (Lem.Standard.Variant.basis d) (Lem.Datatype.Adapter.inclusion q.exported.layout)

variable (N : Model q.intro.target) (std : @Standard O d.development.world.types B N.families)
  (σ : Fin k.header.params → Ty O 0) (ok : Implements q.intro.bindings q.exported.layout N σ)
  (i : k.header.Index)

include ok in
/-- At a ground instance the anonymous primitive agrees with the
qualified constructor and any case implementation satisfying its clauses. -/
theorem operation (op : (Y : Type) →
    Case (ν := anchor) (G := k.group) (I := d.development.world.types) N σ i Y)
    (law : CaseLaw q.intro.bindings N std σ i op)
    (c : k.group.Tag i) {a} (o : k.group.Op anchor i c a) :
    letI := d.development.world.types
    d.development.world.runtime _ (q.operations.hom _ (.op anchor i c o)) (params N.families σ) =
      method q.intro.bindings N std σ i op c o := by
  let _ := d.development.world.types
  rw [method_eq _ _ _ _ _ ok _ _ law]
  exact congrFun (congrFun (congrFun q.operations.agrees _) (.op anchor i c o)) _

/-- All assignments, including higher-order parameters. HOL4 uses
fresh monomorphic slots for the pattern operations, never constructor names. -/
theorem family_iff (V : Family.Supply) (t : Core.Sentence k.group.fragment) :
    letI := d.development.world.types
    Family.family.holds (Development.runtime d.development.world)
        (Family.sentence V (t.map q.operations.hom)) ↔
      t.holds ⟨d.development.world.types, q.exported.layout.model⟩ := by
  let _ := d.development.world.types
  erw [Family.sat_iff, Core.Sentence.holds_map, Core.Interpretation.reduct, Development.runtime]
  rw [q.operations.agrees]

end Published
end Silmaril.Logic.HOL4.FromLem.Datatype.Generated
