module

public import Silmaril.Logic.Lem.Directives.Readback.Provenance.Maybe
public import Silmaril.Logic.Lem.Directives.Readback.Provenance.Signatures
import Silmaril.Proofs.Logic.Lem.Directives.Readback.Provenance.Batch

/-! # One model for the selected Maybe printers and the entire claim batch -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Readback.Provenance.Maybe
open Core Standard.VerifiedTargets.Emitted
variable {t ss} {d : Standard.Linked t ss} {L : Options.Inputs d.development.world}
  {rows fields} (c : Certificate d L rows fields)
  (K : @Model d.development.world.types Options.fragment)

/-- Every non-residual use is explained by an original replacement. -/
theorem Certificate.classify {r} (a : Consumer (Options.reader d L)) (hr : r ∈ a.refs _) :
    r ∈ residual ∨ ∃ e ∈ c.links.entries, r ∈ nativeRefs (t == .isabelle) e.request ∧ c.batch.origin r := by
  rcases Proofs.split c ((Subject.claim a.subject).uses a.read.checked.decoded hr) with h | ⟨e, he, use⟩
  · exact .inl h
  · exact .inr ⟨e, he, use, (c.batch.replacement e.entry.printer e.owner).2 r use⟩

/-- The shared typed key determines the *full* polymorphic reference. -/
theorem profile_unique {x y : Ref Options.Schemas.fragment 0} (h : (profile t).identity x = (profile t).identity y) :
    x = y := Options.Schemas.typed_key_injective (t == .isabelle) h

theorem Certificate.aligned :
    c.agreement K ↔ ∀ r ∈ (Options.table (t == .isabelle)).instances, AgreesAt K (Options.model L.view) r :=
  Proofs.aligned c K

/-- Constructor and primitive laws plus the native branch equations
characterize agreement. No claim truth is assumed. -/
theorem Certificate.equations :
    c.agreement K ↔ (∀ r ∈ Options.initial, AgreesAt K (Options.model L.view) r) ∧
      ∀ b ∈ Options.equations (t == .isabelle), b.Holds K :=
  (c.aligned K).trans ((Options.specifies L.view _).iff K).symm

/-- Recover the value of the reported polymorphic instance, using
the same option layout for all occurrences. -/
theorem Certificate.schema (ok : c.agreement K) {r} (h : r ∈ (Options.table (t == .isabelle)).instances) :
    letI := d.development.world.types
    ∃ text x, (text, x) ∈ (profile t).terms ∧ (profile t).termFields text x ∈ rows ∧
      (profile t).identity x = (Options.table (t == .isabelle)).key r ∧
      HEq (x.eval (Options.Schemas.model (Options.Schemas.coordinates rfl L.valid)) Fin.elim0)
        (r.eval K Fin.elim0) := by
  obtain ⟨text, x, hu, same, row, _⟩ := (c.batch.origin_iff).mpr h
  exact ⟨text, x, hu, row, same, (Options.Schemas.agrees_of_key L r h x same).trans
    (heq_of_eq ((c.aligned K).mp ok r h).symm)⟩

theorem Certificate.value (ok : c.agreement K) (a : Consumer (Options.reader d L)) :
    letI := d.development.world.types
    a.read.checked.term.value K Fin.elim0 = a.subject.claim.run :=
  c.batch.value K a (fun r hr => (c.aligned K).mp ok r (Batch.imported hr))

section HOL4
open HOL4.FromLem
variable {d : Standard.Linked .hol ss} {L : Options.Inputs d.development.world}
  (c : Certificate d L rows fields) {O : HOL4.TypeOps} (B : HOL4.FromLem.Library O) (S : HOL4.Signature O)
  (N : HOL4.KernelModel O) (std : @HOL4.FromLem.Standard _ d.development.world.types B N.families)

/-- Use exactly the operations of the common HOL4 kernel model. -/
theorem Certificate.hol4
    (ok : ∀ r ∈ (Options.table false).instances,
      Globals.AgreesAt (Options.declaredGlobals B S) (Options.model L.view) (N.restrict S) Fin.elim0 r) :
    c.agreement (Ground.fromHOL4 N std (Options.declaredGlobals B S)) :=
  (c.aligned _).mpr fun r hr => (Ground.eval_ofRead _ r).trans ((Instances.hol4_iff _ _ std _ r).mpr (ok r hr) _ _)

end HOL4

section Isabelle
variable {d : Standard.Linked .isabelle ss} {L : Options.Inputs d.development.world}
  (c : Certificate d L rows fields) (o : Order.Inputs d.development.world)
  (locals : List (Ty 0)) {N : HOLLight.Model (Joint.table.layout locals).sig}
  (E : Lem.ToHOL.AtomEquiv d.development.world.types (Joint.table.layout locals) Fin.elim0 N)

/-- Read the same specialized slots used by the shared Isabelle
batch. There is one carrier identification for all occurrences. -/
noncomputable def slotModel : @Model d.development.world.types Options.fragment :=
  Ground.ofRead (fun r => Instances.ofSlots (Joint.table.binding locals) E (r.map Joint.options.map))

theorem Certificate.isabelle
    (ok : ∀ k ∈ Joint.table.instances, (Instances.ofSlots (Joint.table.binding locals) E).agrees
      (Joint.model o.view L.view) k) : c.agreement (slotModel locals E) :=
  (c.aligned _).mpr fun r hr => (Ground.eval_ofRead _ r).trans
    ((ok _ (Joint.options.mem r hr)).trans (Joint.option_ok _ _ r hr))

end Isabelle
end Silmaril.Logic.Lem.Directives.Readback.Provenance.Maybe
