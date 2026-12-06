module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeFieldReloc.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeFuncStep.Thms
public import Silmaril.Wasm.Wax.Full.Conditions.InstrItems
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.FuncOwner.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeFieldReloc

@[expose] public section

/-! # The second-pass function field of the operator-tree template, at any locations

`lowerLocatedRec_relocTreeField` bridges the canonical `lowerLocatedRec_treeField_elab` to
**any field `f` with `relocLocatedField l f = relocLocatedField l (treeField t e)`**, in either
owner mode, for rotation-free `e` with `e.depth ≤ 99999`:
* `f` is `.func x ty (some s) (none, [i]) as`, where `x` is named `f_0`, `s` is `TreeSignLike t`
  (parameters `x_0` and `x_1` at any locations, of type `vt`, with result `[vt]`), `i` is shaped,
  and `as` is relocation-equal to `[export "run"]` (`treeField_func_of_reloc`);
* the step elaborates `i` to `[e.typedAt i 3]` with the concrete store of
  `elabFuncWith_shaped`;
* **whenever** the typed lowering `lowerFuncWith … x ty (some s) [e.typedAt i 3] as none`
  returns `field`, and `guardedExportFields .func x.desc as` returns `guarded`, the emitted
  fields are `st.out ++ [field] ++ startFields x.desc as ++ guarded`.

The typed lowering, at the relocated names, signature and attributes, is an **explicit
hypothesis**; this lane does not prove it. This is one field of the second pass, not the whole
driver: the type field, the first pass and the module-level composition are not covered here. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Lower Silmaril.Wasm.Wax.Full.Lower.FuncOwner

theorem instrItems_shaped {e : OpTree} {i : Instr Loc} (hsh : e.Shaped i) :
    Conditions.instrItems i = [] :=
  @Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeFieldReloc.instrItems_shaped
    e i hsh

theorem treeSignLike_of_reloc (l : Loc) (t : Silmaril.Wasm.IntType) (s : FuncType)
    (h : relocFuncType l s = relocFuncType l (treeSign t)) : TreeSignLike t s :=
  @Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeFieldReloc.treeSignLike_of_reloc
    l t s h

/-- **Inversion**: a field equal to `treeField t e` up to locations is a function field with
a tree-like signature, a shaped body and relocation-equal attributes. -/
theorem treeField_func_of_reloc (l : Loc) (t : Silmaril.Wasm.IntType) (e : OpTree)
    (he : OpTree.NoRot e) (f : Located (ModuleField Loc))
    (hf : relocLocatedField l f = relocLocatedField l (treeField t e)) :
    ∃ x ty s i as, f.desc = .func x ty (some s) (none, [i]) as ∧ TreeSignLike t s ∧
      e.Shaped i ∧ x.desc = Convert.funcName 0 ∧
      as.map (relocAttribute l) = [Convert.stringAttr "export" "run"].map (relocAttribute l) :=
  @Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeFieldReloc.treeField_func_of_reloc
    l t e he f hf

theorem funcStep_treeBodyAt (f : Located (ModuleField Loc)) (n : Ident) (typ : Option Ident)
    (t : Silmaril.Wasm.IntType) (s : FuncType) (hs : TreeSignLike t s)
    {e : OpTree} {i : Instr Loc} (hsh : e.Shaped i)
    (hd : e.depth ≤ 99999) (attrs : List Attribute) (st : FieldState) (C : FieldCtx)
    (globals : List (String × Bool × ValType)) (ownerRun : Loc → Bool → Option Nat) :
    ∃ store : Store,
      store.nodes.size = 3 + e.leaves ∧ StoreInv store 3 ⟨Convert.numType (.int t), none⟩ ∧
      (∀ j, j < 3 →
        store.nodes[j]? = some (.root (.valtype ⟨Convert.numType (.int t), none⟩))) ∧
      ∀ field guarded,
        lowerFuncWith C.lanes ⟨store, { C.info with sideRemap := fun _ _ => none }⟩ n typ
          (some s) [e.typedAt i 3] attrs none = .ok field →
        guardedExportFields .func n.desc attrs = .ok guarded →
        (funcStep f n typ (some s) none [i] attrs st C globals ownerRun).map
            (·.out) = .ok (st.out ++ ([field] ++ startFields n.desc attrs ++ guarded)) :=
  @Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeFieldReloc.funcStep_treeBodyAt
    f n typ t s hs e i hsh hd attrs st C globals ownerRun

/-- **The relocated function field**, second pass, either owner mode; the typed lowering is an
explicit hypothesis. -/
theorem lowerLocatedRec_relocTreeField (l : Loc) (t : Silmaril.Wasm.IntType) (e : OpTree)
    (he : OpTree.NoRot e) (hd : e.depth ≤ 99999) (f : Located (ModuleField Loc))
    (hf : relocLocatedField l f = relocLocatedField l (treeField t e)) (st : FieldState)
    (C : FieldCtx) (hg : C.globalsOnly = false) :
    ∃ x ty s i as, f.desc = .func x ty (some s) (none, [i]) as ∧ TreeSignLike t s ∧
      e.Shaped i ∧ x.desc = Convert.funcName 0 ∧
      as.map (relocAttribute l) = [Convert.stringAttr "export" "run"].map (relocAttribute l) ∧
      ∃ store : Store,
        store.nodes.size = 3 + e.leaves ∧
        StoreInv store 3 ⟨Convert.numType (.int t), none⟩ ∧
        (∀ j, j < 3 →
          store.nodes[j]? = some (.root (.valtype ⟨Convert.numType (.int t), none⟩))) ∧
        ∀ field guarded,
          lowerFuncWith C.lanes ⟨store, { C.info with sideRemap := fun _ _ => none }⟩ x ty
            (some s) [e.typedAt i 3] as none = .ok field →
          guardedExportFields .func x.desc as = .ok guarded →
          (lowerLocatedRec f st C).map (·.out) =
            .ok (st.out ++ ([field] ++ startFields x.desc as ++ guarded)) :=
  @Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeFieldReloc.lowerLocatedRec_relocTreeField
    l t e he hd f hf st C hg

end Silmaril.Wasm.Wax.Full.Decompile.Param
