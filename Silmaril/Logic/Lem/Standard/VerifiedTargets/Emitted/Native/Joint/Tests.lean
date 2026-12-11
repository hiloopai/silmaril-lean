module

import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Joint.Maybe
import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Joint.Transfer
meta import Lean.Util.CollectAxioms

/-! # Shared specializations, incompatible numberings and a conflicting operation -/

namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Joint
open Core
open Institution.Metatheory (HolSig)
open CategoryTheory (homOfLE)

private theorem bool_unique : (Boolean.table true).instances.Nodup :=
  List.Nodup.of_map (Boolean.table true).key (by decide +kernel)

private theorem order_unique : (Order.table true).instances.Nodup :=
  List.Nodup.of_map (Order.table true).key (by decide +kernel)

private theorem table_unique : table.instances.Nodup := List.Nodup.of_map table.key distinct

/-- Slot zero is unary negation in Bool and binary conjunction in
Basic_classes. No signature in the prefix category extends both. -/
private theorem numbering (xs ys : List (Ty 0)) :
    ¬ ∃ H : HolSig, ((Boolean.table true).layout xs).sign ≤ H ∧ ((Order.table true).layout ys).sign ≤ H := by
  classical
  rintro ⟨H, b, o⟩
  have hb : (((Boolean.table true).layout xs).sign.sig.consts[0]?) = some ⟨0, .arr .bool .bool⟩ := by
    unfold ImportsTable.layout; rw [bool_unique.dedup]; rfl
  have ho : (((Order.table true).layout ys).sign.sig.consts[0]?) = some ⟨0, .arr .bool (.arr .bool .bool)⟩ := by
    unfold ImportsTable.layout; rw [order_unique.dedup]; rfl
  cases (Institution.Metatheory.HOL.lookup_of_prefix b.2 hb).symm.trans
    (Institution.Metatheory.HOL.lookup_of_prefix o.2 ho)

private def locals := [Order.ord, Options.opt]
private noncomputable abbrev small := ((Boolean.table true).binding locals)
private noncomputable abbrev big := table.binding locals

private theorem types : ((Boolean.table true).layout locals).types = (table.layout locals).types := by
  classical
  unfold ImportsTable.layout
  rw [bool_unique.dedup, table_unique.dedup]
  decide +kernel

private theorem slots : (small.map bools.map).refs <+: big.refs := by
  classical
  change (Boolean.table true).instances.dedup.map _ <+: table.instances.dedup
  rw [bool_unique.dedup, table_unique.dedup]
  exact ⟨table.instances.drop 5, rfl⟩

variable {D : TypeModel} (l : Order.X D ≃ ToIsabelle.Basic.Order.carrier.{0}.val) (m : Options.X D ≃ Option Bool)

private theorem bool_reduct :
    let h := small.sign_le big bools.map types slots
    (Isabelle.HOL.inst.{0}.I.map (homOfLE h)).mod.obj (Isabelle.HOL.model (big.model (model l m) Fin.elim0)) =
      Isabelle.HOL.model (small.model (@Library.Boolean.model D) Fin.elim0) :=
  bools.model_reduct locals (bool_ok l m) locals types slots

private def eqBool := Boolean.ref (.bin .equiv)
private def shared := Options.ref .equiv
private def overloaded := Options.ref .eq

private theorem bool_mem : eqBool ∈ (Boolean.table true).instances :=
  List.mem_map_of_mem (by decide +kernel)
private theorem shared_mem : shared ∈ (Options.table true).instances :=
  List.mem_map_of_mem (by decide +kernel)
private theorem over_mem : overloaded ∈ (Options.table true).instances :=
  List.mem_map_of_mem (by decide +kernel)

/-- Same qualified name at two types. The Boolean instance from
both libraries is one actual slot, distinct from option equality. -/
private theorem equality_slots :
    (Boolean.table true).name eqBool = ["HOL", "eq"] ∧ (Options.table true).name overloaded = ["HOL", "eq"] ∧
    table.slot (eqBool.map bools.map) = table.slot (shared.map options.map) ∧
      table.slot (shared.map options.map) ≠ table.slot (overloaded.map options.map) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  rw [ne_eq, table.slot_eq_iff unique (options.mem _ shared_mem) (options.mem _ over_mem)]
  decide +kernel

private def wrong : @Model D Options.fragment
  | _, .op .equiv, _ => fun _ _ => false
  | _, .op o, δ => Options.model m _ (.op o) δ

private theorem collision :
    ¬ ∃ N : @Model D fragment, bools.Agrees Library.Boolean.model N ∧ options.Agrees (wrong m) N := by
  rintro ⟨K, h, g⟩
  have same := (h eqBool bool_mem).symm.trans (g shared shared_mem)
  cases congrFun (congrFun same true) true

section HOL4
open HOL4.FromLem
variable {O : HOL4.TypeOps} (B : HOL4.FromLem.Library O) {S : HOL4.Signature O}

@[instance_reducible] private def pointed (bit : Bool) : TypeModel := ⟨fun _ _ _ => ⟨Bool, bit⟩⟩

/-- Even equal carrier types with different default points can
obstruct a common Standard family. -/
private theorem type_collision (sep : B.Separated) :
    ¬ ∃ H, ∀ i, @HOL4.FromLem.Standard O (pointed i) B H := by
  intro h
  let x : HOL4.FromLem.Nominal := ⟨Directives.Linker.OrderingTokens.head, Datatype.Adapter.anchor⟩
  have e := (joint_standard_iff (fun _ => B) pointed (fun _ => sep)).mp h false true x x rfl
  have bad : (⟨Bool, false⟩ : HOL.Pointed) = ⟨Bool, true⟩ := eq_of_heq e
  cases bad

private def batch (decl : Options.declared B S) : HOL4Batch D B S :=
  ⟨_, _, _, _, _, Options.named B S decl, Options.nativeLogic B S m⟩

/-- For separated libraries swapping None and Some false gives an individually
realizable coordinate system. The visible option$NONE at bool
cannot implement both of them. -/
private theorem none_collision (decl : Options.declared B S) :
    ¬ ∃ K, @HOL4.FromLem.Standard O D B K.families ∧ (batch m B decl).Aligned K ∧
      (batch (m.trans (Equiv.swap none (some false))) B decl).Aligned K := by
  rintro ⟨K, std, a, b⟩
  have h := HOL4Batch.compatible_of_aligned std a b
  have hit : Options.ref .absent ∈ (batch m B decl).external := by
    constructor
    · exact List.mem_map_of_mem (by decide +kernel)
    · intro hit
      obtain ⟨o, ho, eq⟩ := List.mem_map.mp hit
      have same := congrArg (fun r : Ref Options.fragment 0 => Ground.op r.sym) eq
      change o = .absent at same
      subst o; exact (by decide +kernel : Options.Op.absent ∉ Options.primitive) ho
  have bad : m.symm none = m.symm (some false) :=
    eq_of_heq (h (Options.ref .absent) hit (Options.ref .absent) hit rfl)
  cases m.symm.injective bad

end HOL4

run_elab do
  for thm in [``core_reducts_iff, ``hol4_reducts_iff, ``hol4_signature_iff, ``isabelle_reducts_iff,
      ``linked_reducts_iff, ``placements_iff, ``isabelle_placements_iff, ``source_iff,
      ``HOL4.FromLem.joint_standard_iff, ``HOL4Batch.realizeAt, ``HOL4Batch.joint_iff,
      ``Branch.specialization_iff, ``HOL4Batch.equation_map_iff, ``ClaimTable.hol4_joint_iff, ``ClaimTable.isabelle_joint_iff,
      ``ImportsTable.Placement.model_reduct, ``ImportsTable.Placement.equation_map_iff,
      ``ImportsTable.Placement.agrees_iff, ``reduct_expand, ``availableParts, ``hol4Parts,
      ``numbering, ``bool_reduct, ``equality_slots, ``collision, ``none_collision, ``type_collision] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {thm}"

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Joint
