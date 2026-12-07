module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LTreeDriver.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LTreeBody.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundLowerAt.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundModuleReloc.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDLowerAt
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeResolve

set_option linter.unusedSimpArgs false

@[expose] public section

/-! # Proofs: the parametric declared-local `LTree` body through the located driver

`lowerModule_dlBody` follows `ParamDLowerAt.lowerD_of` (#9322). The body is `dlBody`, and the
witnesses are #9381's `elabFuncWith_dl` and `mapM_dl_code`. The code's shape lemmas
(`mem_dlTcode`, `preorder_dlTcode`) discharge the post-pass conditions. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLTreeDriver

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDLowerAt

theorem mem_ltcode {m : Nat} (t : Silmaril.Wasm.IntType) : ∀ (e : LTree m), ∀ i ∈ e.tcode t,
    (∃ x, i = .localGet x) ∨ (∃ op, i = .binOp op)
  | .local k, i, h => by simp [LTree.tcode] at h; exact Or.inl ⟨_, h⟩
  | .bin o a b, i, h => by
    simp only [LTree.tcode, List.mem_append, List.mem_singleton] at h
    rcases h with (h | h) | h
    · exact mem_ltcode t a i h
    · exact mem_ltcode t b i h
    · exact Or.inr ⟨_, h⟩

theorem mem_dlTcode {m : Nat} (t : Silmaril.Wasm.IntType) (ws : List (Nat × LTree m))
    (e : LTree m) : ∀ i ∈ dlTcode t ws e,
      (∃ x, i = .localGet x) ∨ (∃ op, i = .binOp op) ∨ (∃ x, i = .localSet x) := by
  intro i hi
  simp only [dlTcode, List.mem_append, List.mem_flatMap, List.mem_singleton] at hi
  rcases hi with ⟨w, _, hw | hw⟩ | hi
  · rcases mem_ltcode t w.2 i hw with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨_, hw⟩)
  · rcases mem_ltcode t e i hi with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

theorem preorder_flat : ∀ (l : List Target.TInstr),
    (∀ i ∈ l,
      (∃ x, i = .localGet x) ∨ (∃ op, i = .binOp op) ∨ (∃ x, i = .localSet x)) →
    Target.preorderList l = l
  | [], _ => rfl
  | i :: l, h => by
    have hl := preorder_flat l (fun j hj => h j (by simp [hj]))
    rcases h i (by simp) with ⟨x, rfl⟩ | ⟨op, rfl⟩ | ⟨x, rfl⟩ <;>
      simp [Target.preorderList, hl] <;> rfl

theorem hrefs_dl {m : Nat} (t : Silmaril.Wasm.IntType) (ws : List (Nat × LTree m)) (e : LTree m) :
    ∀ i ∈ Target.preorderList (dlTcode t ws e), Lower.typeRefs i = [] := by
  rw [preorder_flat _ (mem_dlTcode t ws e)]
  intro i hi
  rcases mem_dlTcode t ws e i hi with ⟨x, rfl⟩ | ⟨op, rfl⟩ | ⟨x, rfl⟩ <;> rfl

theorem hfun_dl {m : Nat} (t : Silmaril.Wasm.IntType) (ws : List (Nat × LTree m)) (e : LTree m) :
    Lower.refFuncs (Target.preorderList (dlTcode t ws e)) = [] := by
  unfold Lower.refFuncs
  rw [preorder_flat _ (mem_dlTcode t ws e), List.filterMap_eq_nil_iff]
  intro i hi
  rcases mem_dlTcode t ws e i hi with ⟨x, rfl⟩ | ⟨op, rfl⟩ | ⟨x, rfl⟩ <;> rfl

theorem flatten_dl {m : Nat} (t : Silmaril.Wasm.IntType) (ws : List (Nat × LTree m))
    (e : LTree m) (ds : List (Instr Loc)) :
    (ds.map (fun _ => ([] : List Target.TInstr)) ++
      (ws.map (fun w => w.2.tcode t ++
          [(.localSet (.id (Convert.localName w.1)) : Target.TInstr)]) ++ [e.tcode t])).flatten =
      dlTcode t ws e := by
  simp [dlTcode, List.flatten_append, List.flatMap, Function.comp_def]

/-- A body relocation-equal to `dlBody` is declarations, `LTree` writes and an `LTree` value. -/
theorem body_of_reloc_dl (t : Silmaril.Wasm.IntType) (nl : Nat) (ws : List (Nat × LTree (2 + nl)))
    (e : LTree (2 + nl)) (hwr : ∀ w ∈ ws, w.2.NoRot) (her : e.NoRot) (bs : List (Instr Loc))
    (h : relocInstrs ⟨0, 0⟩ bs = relocInstrs ⟨0, 0⟩ (dlBody t nl ws e)) :
    ∃ ds js i, bs = ds ++ js ++ [i] ∧ List.Forall₂ (DeclShaped t) (dDeclIdx nl) ds ∧
      List.Forall₂ (fun w j => w.2.SetLocal w.1 j) ws js ∧ e.Shaped i ∧ e.NoHints i := by
  rw [relocInstrs_eq_map, relocInstrs_eq_map, dlBody] at h
  obtain ⟨ds, rest, rfl, hds, hrest⟩ := split_map_eq _ bs _ _ h
  obtain ⟨js, irs, rfl, hjs, hi⟩ := split_map_eq _ rest _ _ hrest
  rcases irs with _ | ⟨i, _ | ⟨_, _⟩⟩ <;> simp at hi
  refine ⟨ds, js, i, by simp, ?_, ?_, LTree.shaped_of_reloc _ e her i hi,
    LTree.noHints_of_reloc _ e i her hi⟩
  · exact forall₂_map_flip (R := fun x y => relocInstr ⟨0, 0⟩ x = relocInstr ⟨0, 0⟩ y)
      (fun k => (DStmt.decl k).wax t) ds _
      (fun x k _ h => declShaped_of_reloc _ t k x h) (forall₂_of_map_eq _ ds _ hds)
  · exact forall₂_map_flip (R := fun x y => relocInstr ⟨0, 0⟩ x = relocInstr ⟨0, 0⟩ y)
      (fun w => Convert.mk (.set (Convert.ident (Convert.localName w.1)) none w.2.wax)) js _
      (fun x w hw h => setLocalL_of_reloc _ w.1 w.2 (hwr w hw) x h)
      (forall₂_of_map_eq _ js _ hjs)

/-- **The driver seam.** Production `Lower.lowerModule` on every module equal up to locations to
the bound shell around `dlBody t nl ws e` gives the explicit lowered module. -/
theorem lowerModule_dlBody (t : Silmaril.Wasm.IntType) (nl : Nat)
    (ws : List (Nat × LTree (2 + nl))) (e : LTree (2 + nl))
    (hwr : ∀ w ∈ ws, w.2.NoRot) (hw : ∀ w ∈ ws, w.1 < 2 + nl ∧ w.2.depth ≤ 99997)
    (her : e.NoRot) (hed : e.depth ≤ 99999) (p : Module Loc)
    (hp : SameUpToLoc p (boundModuleAst t (dlBody t nl ws e))) :
    Lower.lowerModule p = .ok
      { name := none,
        fields := [boundTypesField t (boundFieldCtx t (dlBody t nl ws e)).info.remap,
          boundFuncOut t (boundFieldCtx t (dlBody t nl ws e)).info.remap (dlLocals t nl)
            (dlTcode t ws e)] } := by
  obtain ⟨ls, bs, rfl, hbs⟩ := (sameUpToLoc_boundModuleAst_iff t _ p).mp hp
  obtain ⟨ds, js, i, rfl, hds, hjs, hsh, hnh⟩ := body_of_reloc_dl t nl ws e hwr her bs hbs
  obtain ⟨st, hrun, hsz, hinv⟩ :=
    elabFuncWith_dl _ false { boundEnvAt t ls with globals := [] } t nl ws e ds js i hds hjs hw
      hsh hed ls.fnField ⟨Convert.localName 0, ls.x0⟩ ⟨Convert.localName 1, ls.x1⟩ rfl rfl
  have hcode := mapM_dl_code (boundFieldCtxAt t ls (ds ++ js ++ [i])).lanes st
    { (boundFieldCtxAt t ls (ds ++ js ++ [i])).info with sideRemap := fun _ _ => none }
    t nl ws e ds js i hds hjs (fun w hw' => ⟨(hw w hw').1, by have := (hw w hw').2; omega⟩)
    hsh hnh (by unfold Lower.dispatchFuel; omega) hinv (by omega)
  have halloc := (mapM_dDecls_entry (boundFieldCtxAt t ls (ds ++ js ++ [i])).lanes
    ⟨st, { (boundFieldCtxAt t ls (ds ++ js ++ [i])).info with sideRemap := fun _ _ => none }⟩
    t nl ds hds).2.1
  have h := lowerModule_boundModuleAstAt_of t ls (ds ++ js ++ [i]) _ st _
    (declsFrom (Fragment.lowerEntry none (treeSign t).params) (tval t) (dDeclIdx nl))
    hrun hcode (by rw [flatten_dl]; exact hrefs_dl t ws e)
    (by
      rw [halloc]
      intro l hl
      simp only [List.mem_map, List.mem_range] at hl
      obtain ⟨j, -, rfl⟩ := hl
      cases t <;> rfl)
    (by rw [flatten_dl]; exact hfun_dl t ws e)
  rw [h, halloc, remap_boundFieldCtxAt t ls (ds ++ js ++ [i]) (dlBody t nl ws e), flatten_dl]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLTreeDriver
