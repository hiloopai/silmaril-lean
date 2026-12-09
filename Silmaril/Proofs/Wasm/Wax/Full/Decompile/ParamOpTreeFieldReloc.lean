module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeFieldReloc.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeFuncStep.Thms
public import Silmaril.Wasm.Wax.Full.Conditions.InstrItems
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.FuncOwner.Thms

@[expose] public section

/-! # Proofs: the relocated operator-tree function field

* Inversion. `relocLocatedField l f = relocLocatedField l (treeField t e)` makes `f` a `.func`
  field whose name is `f_0`, whose signature is `TreeSignLike t` (`treeSignLike_of_reloc`; a
  relocated numeric value type is itself), whose label is `none`, whose body is one shaped
  instruction (`OpTree.shaped_of_reloc`), and whose attributes are relocation-equal.
* `instrItems_shaped`: a shaped body has no statement items, so the owner-mode equation
  `lowerField_func_owner` applies.
* `funcStep_treeBodyAt`: `funcStep_treeBody` for any `TreeSignLike` signature.
* `lowerLocatedRec_relocTreeField`: these composed, in either owner mode. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeFieldReloc

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param Silmaril.Wasm.Wax.Full.Lower
open Silmaril.Wasm.Wax.Full.Lower.FuncOwner


theorem instrItems_shaped {e : OpTree} {i : Instr Loc} (hsh : e.Shaped i) :
    Conditions.instrItems i = [] := by
  induction hsh with
  | param k x info hints hx =>
    exact Conditions.instrItems_mk_eq_nil _ _ _ (by intro _ _ _ h; cases h)
      (by simp [Conditions.instrChildren])
  | bin o a b op ia ib info hints hop ha hb iha ihb =>
    exact Conditions.instrItems_mk_eq_nil _ _ _ (by intro _ _ _ h; cases h)
      (by simp [Conditions.instrChildren]; exact ⟨iha, ihb⟩)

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
            (·.out) = .ok (st.out ++ ([field] ++ startFields n.desc attrs ++ guarded)) := by
  obtain ⟨x0, x1, hx0, hx1, hp, hr⟩ := hs
  obtain ⟨store, hrun, hsz, hinv, hroots⟩ := elabFuncWith_shaped C.cfg { st.env with globals } t
    hsh hd f.loc x0 x1 hx0 hx1
  refine ⟨store, hsz, hinv, hroots, fun field guarded hlow hg => ?_⟩
  simp only [funcStep, funcSigOf, bind, Except.bind, liftDiag, Except.mapError, hp, hr]
  rw [hrun]
  simp only [hlow, hg, pure, Except.pure, Except.map]


theorem relocValType_numType (l : Loc) (t : Silmaril.Wasm.IntType) (v : ValType)
    (h : relocValType l v = relocValType l (Convert.numType (.int t))) :
    v = Convert.numType (.int t) := by
  cases t <;> cases v <;> simp [relocValType, Convert.numType] at h ⊢

theorem treeSignLike_of_reloc (l : Loc) (t : Silmaril.Wasm.IntType) (s : FuncType)
    (h : relocFuncType l s = relocFuncType l (treeSign t)) : TreeSignLike t s := by
  obtain ⟨ps, rs⟩ := s
  simp only [relocFuncType, treeSign, Convert.L, Located.noLoc, FuncType.mk.injEq, List.map_cons,
    List.map_nil] at h
  obtain ⟨hp, hr⟩ := h
  rcases ps with _ | ⟨p0, _ | ⟨p1, _ | _⟩⟩ <;> simp at hp
  rcases rs with _ | ⟨r0, _ | _⟩ <;> simp at hr
  obtain ⟨⟨o0, v0⟩, l0⟩ := p0
  obtain ⟨⟨o1, v1⟩, l1⟩ := p1
  cases o0 <;> cases o1 <;> simp at hp
  rename_i x0 x1
  obtain ⟨⟨h00, h01⟩, h10, h11⟩ := hp
  refine ⟨x0, x1, ?_, ?_, ?_, ?_⟩
  · simpa [relocIdent, Convert.ident, Convert.L, Located.noLoc] using congrArg Located.desc h00
  · simpa [relocIdent, Convert.ident, Convert.L, Located.noLoc] using congrArg Located.desc h10
  · simp [relocValType_numType l t v0 h01, relocValType_numType l t v1 h11]
  · simp [relocValType_numType l t r0 hr]


/-- **Inversion**: a field equal to `treeField t e` up to locations is a function field with a
tree-like signature, a shaped body and relocation-equal attributes. -/
theorem treeField_func_of_reloc (l : Loc) (t : Silmaril.Wasm.IntType) (e : OpTree)
    (he : OpTree.NoRot e) (f : Located (ModuleField Loc))
    (hf : relocLocatedField l f = relocLocatedField l (treeField t e)) :
    ∃ x ty s i as, f.desc = .func x ty (some s) (none, [i]) as ∧ TreeSignLike t s ∧
      e.Shaped i ∧ x.desc = Convert.funcName 0 ∧
      as.map (relocAttribute l) = [Convert.stringAttr "export" "run"].map (relocAttribute l) := by
  obtain ⟨d, floc⟩ := f
  simp only [relocLocatedField, treeField, Convert.L, Located.noLoc, Located.mk.injEq,
    and_true] at hf
  cases d <;> simp only [relocField, reduceCtorEq] at hf
  rename_i x ty s body as
  obtain ⟨lb, bs⟩ := body
  simp only [ModuleField.func.injEq, Prod.mk.injEq] at hf
  obtain ⟨hx, hty, hs, ⟨hlb, hbs⟩, has⟩ := hf
  cases s <;> simp only [Option.map, reduceCtorEq, Option.some.injEq] at hs
  cases lb <;> simp only [Option.map, reduceCtorEq] at hlb
  rcases bs with _ | ⟨i, _ | _⟩ <;> simp [relocInstrs] at hbs
  rename_i s
  refine ⟨x, ty, s, i, as, rfl, treeSignLike_of_reloc l t s hs,
    OpTree.shaped_of_reloc l e he i hbs, ?_, has⟩
  simpa [relocIdent, Convert.ident, Convert.L, Located.noLoc] using congrArg Located.desc hx


/-- **The relocated function field.** For any field equal to `treeField t e` up to locations,
the second-pass `lowerLocatedRec` (either owner mode) elaborates the body with the concrete
store, and whenever the typed lowering and the export guard succeed, emits their fields.
The typed lowering stays an explicit hypothesis. -/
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
            .ok (st.out ++ ([field] ++ startFields x.desc as ++ guarded)) := by
  obtain ⟨x, ty, s, i, as, hdesc, hs, hsh, hx, has⟩ := treeField_func_of_reloc l t e he f hf
  refine ⟨x, ty, s, i, as, hdesc, hs, hsh, hx, has, ?_⟩
  obtain ⟨d, floc⟩ := f
  simp only at hdesc
  subst hdesc
  have hi : [i].flatMap Conditions.instrItems = [] := by simp [instrItems_shaped hsh]
  cases hown : C.opts.owners with
  | some os =>
    obtain ⟨store, h1, h2, h3, h4⟩ :=
      funcStep_treeBodyAt ⟨_, floc⟩ x ty t s hs hsh hd as st C
      (rollingGlobals C.scopeImports C.selection C.allDefined) os.ownerRun
    refine ⟨store, h1, h2, h3, fun field guarded hlow hgd => ?_⟩
    rw [lowerLocatedRec, lowerField_func_owner _ floc x ty (some s) none [i] as st C os hown hg hi]
    exact h4 field guarded hlow hgd
  | none =>
    obtain ⟨store, h1, h2, h3, h4⟩ :=
      funcStep_treeBodyAt ⟨_, floc⟩ x ty t s hs hsh hd as st C
      (st.env.globals ++ C.allGlobals.filter fun (g, _, _) => !(st.env.globals.any (·.1 == g)))
      (fun _ _ => none)
    refine ⟨store, h1, h2, h3, fun field guarded hlow hgd => ?_⟩
    rw [lowerLocatedRec, lowerField_func_noOwner _ floc x ty (some s) none [i] as st C hown hg]
    exact h4 field guarded hlow hgd

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeFieldReloc
