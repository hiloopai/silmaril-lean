module

import all Silmaril.Logic.Lem.Standard.Carriers
import Silmaril.Logic.Lem.CrossTarget.Collections.Thms
import Silmaril.Logic.Lem.Library.Collections.Client.Closure
import Silmaril.Logic.Lem.Library.Collections.Client.Extrema
import all Silmaril.Logic.Lem.Shallow.Standard

meta import Lean.Util.CollectAxioms

/-! Paired transitive closure from Lem's original declarations and a re-export. -/

namespace Silmaril.Logic.Lem.CrossTarget
open Library.Collections
open scoped Shallow
noncomputable section
set_option maxRecDepth 65536
private abbrev files := Client.Closure.files
private def ss := (fun {ss} (_ : Shallow.Parsed ss) => ss) files

private def batch (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle) :=
  Shallow.success (Standard.linkFiles t files.val (profile := Standard.mathematical t))
    (by rcases ok with rfl | rfl <;> lem_rfl)
private def linked (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle) : Standard.Linked t ss :=
  ⟨(batch t ok).val.1, files.val, files.property, (batch t ok).val.2⟩
private def h := linked .hol (.inl rfl)
private def i := linked .isabelle (.inr rfl)
private def pair : Linked ss true :=
  ⟨h, i, (Shallow.success (compare h i true) (by lem_rfl)).val.down⟩
private theorem ok : linkSources ss true (profile := Standard.mathematical) = .ok pair :=
  (linkSources_iff pair (profile := Standard.mathematical)).mpr
    ⟨Standard.linkSources_of_files files.property (batch .hol (.inl rfl)).property,
     Standard.linkSources_of_files files.property (batch .isabelle (.inr rfl)).property⟩
private theorem layouts : pair.hol.prepared.layouts = pair.isa.prepared.layouts := by lem_rfl

-- The qualified closure contributes a real symbol. Its interpretation
-- agrees for all type assignments, dictionary arguments and relations.
private abbrev Agrees {xs} (d : Linked xs true) (eq : (world d.hol).types = (world d.isa).types)
    (o : Op) : Prop :=
  ∃ x : d.collectionFragment.Const o.profile.lower, x.key = o.slot.key ∧ ∀ δ,
    (world d.hol).runtimeAt d.hol.development.files.extension.types_eq _ x.hol δ =
    (world d.isa).runtimeAt (eq.symm.trans d.hol.development.files.extension.types_eq) _ x.isa δ

private theorem agrees {xs} (d : Linked xs true)
    (run : linkSources xs true (profile := Standard.mathematical) = .ok d)
    (same : d.hol.prepared.layouts = d.isa.prepared.layouts) (o : Op) (has : d.uniformCollection o) :
    Agrees d (d.types_eq run same) o := by
  obtain ⟨x, key⟩ := d.collection_binding has
  exact ⟨x, key, d.collection_eq run same _ x⟩

private theorem closure : Agrees pair (pair.types_eq ok layouts) .closure :=
  agrees pair ok layouts .closure (by lem_rfl)

-- The key may be resolved at an independently recovered scheme.
private def compareExport {t xs} (d : Standard.Linked t xs) (o : Op) : Bool :=
  let w := world d
  match w.lookup o.slot.key with
  | some ⟨s, c⟩ =>
    if e : s = o.profile.lower then (w.symbolEq o.profile.lower (e ▸ c) (e ▸ c)).isSome else false
  | none => false

example : compareExport h .closure && compareExport i .closure := by lem_rfl

example : (pair.require ["Client", "transitiveClosure"]).isOk := by lem_rfl

-- The explicit comparator alternatives have schemes and no meanings.
example : (declared h.development Op.closureByCmp.slot.key).isSome ∧
    (pair.require ["Client", "transitiveClosureByCmp"]).isOk = false ∧
    pair.uniformCollection .closureByCmp = false := ⟨by lem_rfl, by lem_rfl, by lem_rfl⟩

example {ss manual} (d : Linked ss manual) :
    d.uniformCollection .mapUnion = false ∧ d.uniformCollection .ordered = false := ⟨rfl, rfl⟩

-- Qualified foreign declarations keep their val locations. Neither a
-- printer nor a type-only entry contributes a callable common symbol.
private def eh := Client.Extrema.linked .hol (.inl rfl)
private def ei := Client.Extrema.linked .isabelle (.inr rfl)
private def extremaInput := (fun {ss} (_ : Shallow.Parsed ss) => ss) Client.Extrema.files
private def extrema : Linked extremaInput true :=
  ⟨eh, ei, (Shallow.success (compare eh ei true) (by lem_rfl)).val.down⟩

private def absentAt (o : Op) (line : Nat) : Bool :=
  let k := o.slot.key
  let atVal := fun js =>
    let pos := (unavailableSpan k js).start
    pos.file == "set.lem" && pos.line == line
  atVal (jobs eh) && atVal (jobs ei) &&
    !(extrema.require k).isOk && !extrema.uniformCollection o

private theorem unavailableExtrema :
    linkSources extremaInput true = .ok extrema ∧ absentAt .findMin 2 ∧ absentAt .findMax 3 :=
  ⟨(linkSources_iff extrema).mpr (by
    change Standard.linkSources .hol _ = .ok eh ∧ Standard.linkSources .isabelle _ = .ok ei
    exact ⟨Client.Extrema.linked_ok .hol (.inl rfl), Client.Extrema.linked_ok .isabelle (.inr rfl)⟩),
    by lem_rfl, by lem_rfl⟩

run_elab do
  for name in [``closure, ``Linked.entails_collections, ``unavailableExtrema] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end
end Silmaril.Logic.Lem.CrossTarget
