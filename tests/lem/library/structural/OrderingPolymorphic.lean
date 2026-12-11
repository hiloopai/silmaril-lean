module

public import OrderingBatch
public import OrderingSchemaInput
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Joint.Thms
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums.Polymorphic.Tests
import all Init.Data.Repr
meta import Lean.Util.CollectAxioms

/-! # All-type consequences of the actual stored equations at this link -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.OrderingClient.Schemas
open Core Sums.Polymorphic
open scoped Shallow
open Native (isa)
attribute [local irreducible] linked client
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem inventory :
    schemaInput = (exported isa).map (fields isa) ++ Controls.streams isa := by lem_rfl

def originals := schemaInput.take (installed isa).length
def controls := schemaInput.drop (exported isa).length

theorem controls_eq : controls = Controls.streams isa := by
  unfold controls; rw [inventory]; simp

theorem decoded : decode isa (installed isa) originals = some ((installed isa).map (·.term operators)) := by
  have h : originals = (installed isa).map (fields isa) := by
    unfold originals; rw [inventory]; cases isa <;> rfl
  rw [h]; exact decode_map isa _ (stored isa)

def propositions := (decode isa (installed isa) originals).get (by rw [decoded]; rfl)
theorem propositions_eq : propositions = (installed isa).map (·.term operators) :=
  Option.some.inj ((Option.some_get _).trans decoded)

attribute [local irreducible] propositions
abbrev w := linked.development.world
noncomputable def source := interpretation client.L client.z

variable (K : @Model w.types fragment) (h : ∀ δ, Initial client.L (installed isa) K δ)

include h in
theorem principal : (∀ p ∈ propositions, p.close.holds ⟨w.types, K⟩) ↔
    K _ .cmp = w.runtime _ client.z.sym := by
  rw [propositions_eq, List.forall_mem_map]
  exact principal_iff client.L client.z rules K isa h

theorem all_types : ∀ p ∈ propositions, p.close.holds source :=
  (principal source.terms (fun _ _ _ _ _ _ => rfl)).mpr rfl

open HOL4.FromLem in
theorem hol4 (V : Family.Supply) (p) (hp : p ∈ propositions) :
    Family.family.holds source (Family.sentence V p.close) :=
  (Family.sat_iff ..).mpr (all_types p hp)

theorem isabelle (p) (hp : p ∈ propositions) :
    (ToIsabelle.translate p.close).holds (ToIsabelle.expand source) := by
  rw [ToIsabelle.satisfaction, ToIsabelle.restrict_expand]; exact all_types p hp

/-- The three specialized comparator slots of the 14-proposition model
are exactly instances of the same name and principal value. -/
def instances : List (Native.Op × (Fin 4 → Ty 0)) :=
  [(.ordinary, Sums.args₄ fn fn .bool .bool), (.nested, Sums.args₄ Native.mf Native.mf .bool .bool),
    (.mixed, Sums.args₄ fn .bool .bool fn)]

theorem overlap (o σ) (mem : (o, σ) ∈ instances) :
    letI := w.types
    let r : Ref fragment 0 := ⟨Sums.sig, .cmp, σ⟩
    (Sums.Polymorphic.name isa r.sym, r.type) = Native.I.key (Native.ref o) ∧
      HEq (r.eval (model client.L (w.runtime _ client.z.sym)) Fin.elim0)
        ((Native.ref o).eval Native.M Fin.elim0) := by
  simp only [instances, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨rfl, heq_of_eq (Native.at_ref client .ordinary).symm⟩
  · exact ⟨rfl, heq_of_eq (Native.at_ref client .nested).symm⟩
  · exact ⟨rfl, heq_of_eq (Native.at_ref client .mixed).symm⟩

theorem rejects : (controls.take 3).all (fun xs => (readLaw isa Row.ll.law xs).isNone) :=
  controls_eq.symm ▸ Controls.changes isa

theorem different_binder :
    (controls[4]?.bind (readLaw isa (Controls.capture false))) = some ((Controls.capture true).term operators) ∧
      (controls[4]?.bind (readLaw isa (Controls.capture false))) ≠ some ((Controls.capture false).term operators) ∧
      controls[4]? ≠ controls[3]? := by
  rw [controls_eq]
  exact ⟨(Controls.captured isa).1, Controls.rejects_capture isa, fun e => (Controls.captured isa).2 (Option.some.inj e)⟩

theorem captured_false :
    controls[5]? = some ("not" :: fields isa Controls.oneSided) ∧
      (controls[5]?.bind fun xs => readLaw isa Controls.oneSided xs.tail) =
        some (Controls.oneSided.term operators) ∧
      ¬ (Controls.oneSided.term operators).close.holds source := by
  rw [controls_eq]; exact ⟨rfl, Controls.read_refutation isa, Controls.refuted client.L client.z rules⟩

run_elab do
  for thm in [``decoded, ``principal, ``hol4, ``isabelle, ``overlap, ``rejects, ``different_binder, ``captured_false] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {thm}"

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.OrderingClient.Schemas
