module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDSeqElab
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundLowerAt.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundModuleReloc.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DFn.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DResolve.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBoundLowerAt
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBoundLowerCompose
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBoundLowerDriver
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDResolve

set_option linter.unusedSimpArgs false

@[expose] public section

/-! # Proofs: `Task.lowerD` through the located driver

See `Silmaril.Wasm.Wax.Full.Decompile.Param.DLowerAt.Thms`. `body_of_reloc_d` splits a relocated
body with `split_map_eq` and `forall₂_map_flip`. `out_d` is `out_pw` with the declared locals.
`lowerD_of` follows `PwLowerAt.lowerPw_of`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDLowerAt

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerComposeP
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BoundLowerDriverP
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDSeqElab

theorem out_d (f : DFn) (remap : String → String) (hremap : remap "t_0" = "t_0") :
    ({ name := none,
        fields := [boundTypesField f.t remap, boundFuncOut f.t remap (dLocals f) (dTcode f)] } :
      Target.Text.Module) = dLowered f := by
  cases ht : f.t <;> simp [ht, boundTypesField, boundFuncOut, dLowered, Lower.recType, Lower.index,
    Lower.funcType, treeSign, typeName_zero, funcName_zero, localName_zero', localName_one'] <;>
    refine ⟨?_, rfl, hremap, ?_⟩ <;>
    first
    | with_unfolding_all rfl
    | simp [Convert.L, Located.noLoc, Lower.valType, tval, Convert.numType, Convert.ident]

theorem relocInstrs_eq_map (l : Loc) :
    ∀ is : List (Instr Loc), relocInstrs l is = is.map (relocInstr l)
  | [] => rfl
  | i :: is => by simp [relocInstrs, relocInstrs_eq_map l is]

theorem forall₂_of_map_eq {α β : Type} (g : α → β) :
    ∀ (xs ys : List α), xs.map g = ys.map g → List.Forall₂ (fun x y => g x = g y) xs ys
  | [], [], _ => .nil
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact .cons h.1 (forall₂_of_map_eq g xs ys h.2)
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem split_map_eq {α β : Type} (g : α → β) :
    ∀ (xs a b : List α), xs.map g = (a ++ b).map g →
      ∃ xa xb, xs = xa ++ xb ∧ xa.map g = a.map g ∧ xb.map g = b.map g
  | xs, [], b, h => ⟨[], xs, rfl, rfl, by simpa using h⟩
  | [], _ :: _, b, h => by simp at h
  | x :: xs, y :: a, b, h => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
    obtain ⟨xa, xb, rfl, ha, hb⟩ := split_map_eq g xs a b h.2
    exact ⟨x :: xa, xb, rfl, by simp [h.1, ha], hb⟩

theorem forall₂_map_flip {α γ : Type} {R : α → α → Prop} {P : γ → α → Prop}
    (w : γ → α) :
    ∀ (xs : List α) (ys : List γ), (∀ x y, y ∈ ys → R x (w y) → P y x) →
      List.Forall₂ R xs (ys.map w) → List.Forall₂ P ys xs
  | [], [], _, _ => .nil
  | x :: xs, y :: ys, hP, .cons h hs =>
    .cons (hP x y (by simp) h)
      (forall₂_map_flip w xs ys (fun x' y' hy => hP x' y' (by simp [hy])) hs)
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h

/-- The decompiled body: the declarations, the writes, then the read. -/
theorem dBody_eq (f : DFn) :
    (dStmts f).map (DStmt.wax f.t) =
      (dDeclIdx f.nl).map (fun k => (DStmt.decl k).wax f.t) ++
        ((f.ws.map fun w => (w.1.val, w.2)).map (fun w => (DStmt.set w.1 w.2).wax f.t) ++
          [(DStmt.read f.r.val).wax f.t]) := by
  simp [dStmts, dDeclIdx, List.map_append, Function.comp_def]

/-- A body relocation-equal to the decompiled body is declarations, writes, then a read. -/
theorem body_of_reloc_d (f : DFn) (hwr : ∀ w ∈ f.ws, w.2.NoRot) (bs : List (Instr Loc))
    (h : relocInstrs ⟨0, 0⟩ bs = relocInstrs ⟨0, 0⟩ ((dStmts f).map (DStmt.wax f.t))) :
    ∃ ds js jr, bs = ds ++ js ++ [jr] ∧ List.Forall₂ (DeclShaped f.t) (dDeclIdx f.nl) ds ∧
      List.Forall₂ (fun w j => w.2.SetLocal w.1 j) (f.ws.map fun w => (w.1.val, w.2)) js ∧
      GetLocal f.r.val jr := by
  have hwr' : ∀ w ∈ f.ws.map (fun w => (w.1.val, w.2)), w.2.NoRot := by
    intro w hw; simp only [List.mem_map] at hw; obtain ⟨w', hw', rfl⟩ := hw; exact hwr w' hw'
  rw [relocInstrs_eq_map, relocInstrs_eq_map, dBody_eq] at h
  obtain ⟨ds, rest, rfl, hds, hrest⟩ := split_map_eq _ bs _ _ h
  obtain ⟨js, jrs, rfl, hjs, hjr⟩ := split_map_eq _ rest _ _ hrest
  rcases jrs with _ | ⟨jr, _ | ⟨_, _⟩⟩ <;> simp at hjr
  refine ⟨ds, js, jr, by simp, ?_, ?_, getLocal_of_reloc _ f.t f.r.val jr hjr⟩
  · exact forall₂_map_flip (R := fun x y => relocInstr ⟨0, 0⟩ x = relocInstr ⟨0, 0⟩ y)
      (fun k => (DStmt.decl k).wax f.t) ds _
      (fun x k _ h => declShaped_of_reloc _ f.t k x h) (forall₂_of_map_eq _ ds _ hds)
  · exact forall₂_map_flip (R := fun x y => relocInstr ⟨0, 0⟩ x = relocInstr ⟨0, 0⟩ y)
      (fun w => (DStmt.set w.1 w.2).wax f.t) js _
      (fun x w hw h => setLocal_of_reloc _ f.t w.1 w.2 (hwr' w hw) x h)
      (forall₂_of_map_eq _ js _ hjs)

theorem flatten_d (f : DFn) (ds : List (Instr Loc)) :
    (ds.map (fun _ => ([] : List Target.TInstr)) ++
      ((f.ws.map fun w => ((w.1.val : Nat), w.2)).map (fun (w : Nat × OpTree) => w.2.tcode f.t ++
          [(.localSet (.id (Convert.localName w.1)) : Target.TInstr)]) ++
        [[(.localGet (.id (Convert.localName f.r.val)) : Target.TInstr)]])).flatten =
      dTcode f := by
  simp [dTcode, List.flatten_append, List.flatMap, Function.comp_def]

theorem hrefs_d (f : DFn) : ∀ i ∈ Target.preorderList (dTcode f), Lower.typeRefs i = [] := by
  rw [Param.DResolveP.preorder_d]
  intro i hi
  rcases Param.DResolveP.mem_d f i hi with ⟨x, rfl⟩ | ⟨op, rfl⟩ | ⟨x, rfl⟩ <;> rfl

theorem hfun_d (f : DFn) : Lower.refFuncs (Target.preorderList (dTcode f)) = [] := by
  unfold Lower.refFuncs
  rw [Param.DResolveP.preorder_d,
    Param.DResolveP.filterMap_d f _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)]

/-- **`Task.lowerD`** for rotation-free writes within the production fuel. -/
theorem lowerD_of (f : DFn) (hwr : ∀ w ∈ f.ws, w.2.NoRot)
    (hwd : ∀ w ∈ f.ws, w.2.depth ≤ 99997) : Task.lowerD f := by
  intro p hp
  rw [ast_d] at hp
  obtain ⟨ls, bs, rfl, hbs⟩ := (sameUpToLoc_boundModuleAst_iff f.t _ p).mp hp
  obtain ⟨ds, js, jr, rfl, hds, hjs, hjr⟩ := body_of_reloc_d f hwr bs hbs
  have hw : ∀ w ∈ f.ws.map (fun w => (w.1.val, w.2)),
      w.1 < 2 + f.nl ∧ w.2.depth ≤ 99997 := by
    intro w hw; simp only [List.mem_map] at hw; obtain ⟨w', hw', rfl⟩ := hw
    exact ⟨w'.1.isLt, hwd w' hw'⟩
  obtain ⟨st, hrun, hsz, hinv⟩ :=
    elabFuncWith_d _ false { boundEnvAt f.t ls with globals := [] } f.t f.nl _ f.r.val ds js jr
      hds hjs hw f.r.isLt hjr ls.fnField
      ⟨Convert.localName 0, ls.x0⟩ ⟨Convert.localName 1, ls.x1⟩ rfl rfl
  have hcode := mapM_d_code (boundFieldCtxAt f.t ls (ds ++ js ++ [jr])).lanes st
    { (boundFieldCtxAt f.t ls (ds ++ js ++ [jr])).info with sideRemap := fun _ _ => none }
    f.t f.nl _ f.r.val ds js jr hds hjs
    (fun w hw' => ⟨(hw w hw').1, by have := (hw w hw').2; omega⟩) f.r.isLt hjr hinv
    (by omega)
  have halloc := (mapM_dDecls_entry (boundFieldCtxAt f.t ls (ds ++ js ++ [jr])).lanes
    ⟨st, { (boundFieldCtxAt f.t ls (ds ++ js ++ [jr])).info with sideRemap := fun _ _ => none }⟩
    f.t f.nl ds hds).2.1
  have h := lowerModule_boundModuleAstAt_of f.t ls (ds ++ js ++ [jr]) _ st _
    (declsFrom (Fragment.lowerEntry none (treeSign f.t).params) (tval f.t) (dDeclIdx f.nl))
    hrun hcode (by rw [flatten_d]; exact hrefs_d f)
    (by
      rw [halloc]
      intro l hl
      simp only [List.mem_map, List.mem_range] at hl
      obtain ⟨j, -, rfl⟩ := hl
      cases f.t <;> rfl)
    (by rw [flatten_d]; exact hfun_d f)
  rw [h, halloc, remap_boundFieldCtxAt f.t ls (ds ++ js ++ [jr]) ((dStmts f).map (DStmt.wax f.t)),
    flatten_d]
  exact congrArg Except.ok (out_d f _ (Param.remap_t0 f.t _))

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDLowerAt
