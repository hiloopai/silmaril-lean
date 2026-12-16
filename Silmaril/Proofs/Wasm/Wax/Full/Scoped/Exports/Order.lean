module

public import Silmaril.Wasm.Wax.Full.Scoped.Erase.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.ExportOrder.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Attributes.Defs
import Silmaril.Wasm.Wax.Full.Decompile.ExportNormalize.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerPrefix.Thms
import Mathlib.Data.List.Find
import Mathlib.Data.List.Nodup

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Scoped.Exports

open Silmaril.Wasm Silmaril.Wasm.Wax.Full
open Decompile Decompile.ExportOrder Validation.Intrinsic.Numeric

private theorem names (f : String) (es : List Export) :
    Lower.exports f (es.map fun e => Convert.stringAttr "export" e.name) =
      .ok (es.map Export.name) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have one : Lower.exports f [Convert.stringAttr "export" e.name] = .ok [e.name] :=
      Param.exports_kfnAt f e.name Loc.dummy Loc.dummy
    change Lower.exports f ([Convert.stringAttr "export" e.name] ++ _) = _
    unfold Lower.exports at *
    rw [List.filter_append, List.mapM_append, one, ih]
    rfl

private theorem attributeNames {h} (m : Scoped.Module h) (i : Nat) (hi : i < 2 ^ 32) :
    Lower.exports (Convert.funcName i) (Scoped.attributes h i) =
      .ok ((m.compile.erase.exports.filter (·.index == .func ⟨Convert.idx i⟩)).map Export.name) := by
  rw [Scoped.attributes, ite_eq_left hi]
  exact names _ _

private theorem defsLength {h ds} (fs : Scoped.Functions h ds) :
    fs.compile.erase.length = ds.length := by
  induction fs with
  | nil => rfl
  | cons f rest ih => exact congrArg Nat.succ ih

private theorem importsLength {table} (is : List (Incoming table)) :
    (Validation.CExternType.funcs (is.map fun i => .func i.slot.sig.closed)).length = is.length := by
  induction is with
  | nil => rfl
  | cons i is ih => exact congrArg Nat.succ ih

private theorem contextLength (h : Header) :
    h.context.funcs.length = h.imports.length + h.defs.length := by
  change (Validation.CExternType.funcs _ ++ assigned h.defs).length = _
  simp only [List.length_append, Header.interface, importsLength, assigned, List.length_map]

private abbrev target (i : Nat) : ExternIdx := .func ⟨Convert.idx i⟩

private theorem importsOrder {table} (is : List (Incoming table)) (xs : List ExternIdx) (n : Nat) :
    (is.foldl (fun (acc : List ExternIdx × Nat × Nat) _ =>
      (acc.1 ++ [target acc.2.1], acc.2.1 + 1, acc.2.2)) (xs, n, 0)).1 =
      xs ++ (List.range' n is.length).map target := by
  induction is generalizing xs n with
  | nil => simp
  | cons i is ih => simp [List.foldl_cons, ih, List.range', List.append_assoc]

private theorem importCount {h} (m : Scoped.Module h) :
    nfi m.compile.erase = h.imports.length := by
  change (h.sections.assemble []).importedFunctions.length = _
  simp [Silmaril.Wasm.Module.importedFunctions, ModuleSections.assemble,
    Header.sections, List.filterMap_map]

private theorem targets {h} (m : Scoped.Module h) :
    fieldTargets m.compile.erase =
      (List.range (h.imports.length + h.defs.length)).map (fun i => .func ⟨Convert.idx i⟩) := by
  have im : importTargets m.compile.erase = (List.range h.imports.length).map target := by
    change importTargets (h.sections.assemble []) = _
    simp only [importTargets, ModuleSections.assemble, Header.sections, List.foldl_map]
    simpa only [List.nil_append, List.range_eq_range'] using importsOrder h.imports [] 0
  unfold fieldTargets
  rw [im, importCount]
  change _ ++ [] ++ [] ++ (List.range m.funcs.compile.erase.length).map _ = _
  rw [defsLength, List.range_add, List.map_append, List.map_map, List.append_nil, List.append_nil]
  rfl

private theorem exportOk {C es ts} (ok : List.Forall₂ (Validation.ExportOk C) es ts) :
    ∀ e ∈ es, ∃ t, Validation.ExportOk C e t := by
  induction ok with
  | nil => simp
  | cons he _ ih => exact List.forall_mem_cons.mpr ⟨⟨_, he⟩, ih⟩

private theorem covered {h} (m : Scoped.Module h) :
    ∀ e ∈ m.compile.erase.exports, e.index ∈ fieldTargets m.compile.erase := by
  intro e he
  obtain ⟨t, ht⟩ := exportOk m.ready.exports e he
  change e ∈ h.exports.map _ at he
  obtain ⟨out, _, rfl⟩ := List.mem_map.mp he
  cases ht with
  | func resolves =>
    obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp resolves
    rw [contextLength] at bound
    rw [targets]
    refine List.mem_map.mpr ⟨out.index.toNat, List.mem_range.mpr bound, ?_⟩
    simp [Convert.idx, Idx.toNat, Nat.mod_eq_of_lt out.index.value.isLt]

private theorem unique {h} (m : Scoped.Module h) (size : h.imports.length + h.defs.length ≤ 2 ^ 32) :
    (fieldTargets m.compile.erase).Nodup := by
  apply fieldTargets_nodup_of_bounds
  · rw [importCount]
    change h.imports.length + m.funcs.compile.erase.length ≤ _
    rwa [defsLength]
  · change ngi (h.sections.assemble []) + 0 ≤ _
    simp [ngi, ModuleSections.assemble, Header.sections, List.filter_map, Function.comp_def]
  · exact Nat.zero_le _

theorem canonical {h} (m : Scoped.Module h) (size : h.imports.length + h.defs.length ≤ 2 ^ 32) :
    ExportsInFieldOrder (withFieldOrderExports m.compile.erase) :=
  withFieldOrderExports_inFieldOrder _ (unique m size)

theorem perm {h} (m : Scoped.Module h) (size : h.imports.length + h.defs.length ≤ 2 ^ 32) :
    (withFieldOrderExports m.compile.erase).exports.Perm m.compile.erase.exports :=
  withFieldOrderExports_perm _ (unique m size) (covered m)

theorem aliases {h} (m : Scoped.Module h) (size : h.imports.length + h.defs.length ≤ 2 ^ 32)
    (x : ExternIdx) :
    (withFieldOrderExports m.compile.erase).exports.filter (·.index == x) =
      m.compile.erase.exports.filter (·.index == x) :=
  let ⟨hf, hg, hm⟩ := (fieldTargets_nodup_iff _).mp (unique m size)
  ExportNormalize.withFieldOrderExports_filter _ hf hg hm (covered m) x

-- The lookup argument needs no target ordering or typing hypothesis.
private theorem lookup_of_perm {xs ys : List Export} (p : xs.Perm ys)
    (distinct : (xs.map Export.name).Nodup) (name : String) :
    xs.find? (·.name == name) = ys.find? (·.name == name) := by
  apply List.find?_eq_find?_of_perm p
  rintro x ⟨hx, nx⟩ y ⟨hy, ny⟩
  exact List.inj_on_of_nodup_map distinct hx hy
    ((beq_iff_eq.mp nx).trans (beq_iff_eq.mp ny).symm)

theorem lookup {h} (m : Scoped.Module h) (size : h.imports.length + h.defs.length ≤ 2 ^ 32)
    (name : String) :
    (withFieldOrderExports m.compile.erase).exports.find? (·.name == name) =
      m.compile.erase.exports.find? (·.name == name) :=
  (lookup_of_perm (perm m size).symm m.ready.distinct name).symm

private theorem restore (es : List Export) (x : ExternIdx) :
    ((es.filter (·.index == x)).map Export.name).map (fun n => Export.mk n x) =
      es.filter (·.index == x) := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id (es.filter _)]
  apply List.map_congr_left
  intro e he
  have eq := beq_iff_eq.mp (List.mem_filter.mp he).2
  subst x
  rfl

/-- Decode the inline names in source field order, tagging each with its absolute index. -/
theorem fieldOrder {h} (m : Scoped.Module h) (size : h.imports.length + h.defs.length ≤ 2 ^ 32) :
    ((List.range (h.imports.length + h.defs.length)).mapM (fun i =>
      (Lower.exports (Convert.funcName i) (Scoped.attributes h i)).map
        (fun ns => ns.map fun n => Export.mk n (.func ⟨Convert.idx i⟩)))).map List.flatten =
      .ok (withFieldOrderExports m.compile.erase).exports := by
  change _ = Except.ok (Convert.loweredExports m.compile.erase (nfi m.compile.erase) (ngi m.compile.erase))
  rw [loweredExports_eq, targets, List.flatMap_map]
  have aux (xs : List Nat) (b : ∀ i ∈ xs, i < 2 ^ 32) :
      xs.mapM (fun i =>
        (Lower.exports (Convert.funcName i) (Scoped.attributes h i)).map
          (fun ns => ns.map fun n => Export.mk n (target i))) =
        .ok (xs.map fun i => m.compile.erase.exports.filter (·.index == target i)) := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      obtain ⟨bi, bs⟩ := List.forall_mem_cons.mp b
      rw [List.mapM_cons, attributeNames m i bi, ih bs]
      simp only [Except.map, restore, List.map_cons]
      rfl
  rw [aux _ (fun _ hi => Nat.lt_of_lt_of_le (List.mem_range.mp hi) size)]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Scoped.Exports
