module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundShellReloc.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeFieldReloc.Thms
public import Silmaril.Wasm.Wax.Full.Conditions.InstrChildrenSize
public import Silmaril.Wasm.Wax.Full.Conditions.InstrItems

@[expose] public section

/-! # Proofs: body-independent relocation facts for the bound module shell

The private helpers say that each of `Relocate`'s list and option walkers maps `relocInstr`.
They stay private so that no public fact is duplicated. `instrChildren_reloc` checks every
constructor. `instrItems_reloc_nil` is well-founded induction on `sizeOf`, through
`instrChildren_sizeOf_lt`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBoundShellReloc

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem boundModuleAst_eq (t : Silmaril.Wasm.IntType) (ws : List (Instr Loc)) :
    (boundModuleAst t ws)[1]? = some (boundField t ws) := rfl

/-- **Shell inversion, body-independent.** -/
theorem boundField_of_reloc (l : Loc) (t : Silmaril.Wasm.IntType) (ws : List (Instr Loc))
    (f : Located (ModuleField Loc))
    (hf : relocLocatedField l f = relocLocatedField l (boundField t ws)) :
    ∃ x ty s bs as, f.desc = .func x ty (some s) (none, bs) as ∧ TreeSignLike t s ∧
      relocInstrs l bs = relocInstrs l ws ∧ x.desc = Convert.funcName 0 ∧
      as.map (relocAttribute l) = [Convert.stringAttr "export" "run"].map (relocAttribute l) := by
  obtain ⟨d, floc⟩ := f
  simp only [relocLocatedField, boundField, Convert.L, Located.noLoc, Located.mk.injEq,
    and_true] at hf
  cases d <;> simp only [relocField, reduceCtorEq] at hf
  rename_i x ty s body as
  obtain ⟨lb, bs⟩ := body
  simp only [ModuleField.func.injEq, Prod.mk.injEq] at hf
  obtain ⟨hx, hty, hs, ⟨hlb, hbs⟩, has⟩ := hf
  cases s <;> simp only [Option.map, reduceCtorEq, Option.some.injEq] at hs
  cases lb <;> simp only [Option.map, reduceCtorEq] at hlb
  rename_i s
  refine ⟨x, ty, s, bs, as, rfl, treeSignLike_of_reloc l t s hs, hbs, ?_, has⟩
  simpa [relocIdent, Convert.ident, Convert.L, Located.noLoc] using congrArg Located.desc hx


private theorem relocInstrs_eq_map (l : Loc) (is : List (Instr Loc)) :
    relocInstrs l is = is.map (relocInstr l) := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [relocInstrs, ih]

private theorem relocBlock_desc (l : Loc) (b : Located (List (Instr Loc))) :
    (relocBlock l b).desc = b.desc.map (relocInstr l) := by
  obtain ⟨is, _⟩ := b; simp [relocBlock, relocInstrs_eq_map]

private theorem relocOptInstr_eq (l : Loc) (o : Option (Instr Loc)) :
    relocOptInstr l o = o.map (relocInstr l) := by cases o <;> rfl

private theorem relocOptBlock_eq (l : Loc) (o : Option (Located (List (Instr Loc)))) :
    relocOptBlock l o = o.map (relocBlock l) := by cases o <;> rfl

private theorem relocInits_filterMap (l : Loc) (fs : List (Ident × Option (Instr Loc))) :
    (relocInits l fs).filterMap (·.2) = (fs.filterMap (·.2)).map (relocInstr l) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨x, v⟩ := f
    cases v <;> simp [relocInits, relocOptInstr, ih]

private theorem relocNamedBlocks_flat (l : Loc) (bs : List (Ident × Located (List (Instr Loc)))) :
    (relocNamedBlocks l bs).flatMap (·.2.desc) = (bs.flatMap (·.2.desc)).map (relocInstr l) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => obtain ⟨x, b⟩ := b; simp [relocNamedBlocks, relocBlock_desc, ih]

private theorem relocMatchArms_flat (l : Loc)
    (bs : List (MatchPattern × Located (List (Instr Loc)))) :
    (relocMatchArms l bs).flatMap (·.2.desc) = (bs.flatMap (·.2.desc)).map (relocInstr l) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => obtain ⟨x, b⟩ := b; simp [relocMatchArms, relocBlock_desc, ih]

private theorem optBlock_getD (l : Loc) (o : Option (Located (List (Instr Loc)))) :
    (o.map ((fun x => x.desc) ∘ relocBlock l)).getD [] =
      ((o.map (fun x => x.desc)).getD []).map (relocInstr l) := by
  cases o <;> simp [relocBlock_desc]

private theorem optInstr_toList (l : Loc) (o : Option (Instr Loc)) :
    (o.map (relocInstr l)).toList = o.toList.map (relocInstr l) := by
  cases o <;> rfl

theorem instrChildren_reloc (l : Loc) (d : InstrDesc Loc) :
    Conditions.instrChildren (relocDesc l d) = (Conditions.instrChildren d).map (relocInstr l) := by
  cases d <;> simp [Conditions.instrChildren, relocDesc, relocInstrs_eq_map, relocBlock_desc,
    relocOptInstr_eq, relocOptBlock_eq, relocInits_filterMap, relocNamedBlocks_flat,
    relocMatchArms_flat, optBlock_getD, optInstr_toList]
  rename_i arms
  induction arms with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨tg, r, ts, b⟩ := a
    simp only [relocArms, relocArm, List.flatMap_cons, List.map_append, relocBlock_desc] at ih ⊢
    rw [ih]


private theorem relocDesc_ifAnnotation (l : Loc) (d : InstrDesc Loc) :
    (∃ c th el, relocDesc l d = .ifAnnotation c th el) ↔
      (∃ c th el, d = .ifAnnotation c th el) := by
  cases d <;> simp [relocDesc]

/-- **Statement-item emptiness is location-independent.** -/
theorem instrItems_reloc_nil (l : Loc) (i : Instr Loc) :
    Conditions.instrItems (relocInstr l i) = [] ↔ Conditions.instrItems i = [] := by
  induction hn : sizeOf i using Nat.strongRecOn generalizing i with
  | ind n ih =>
    obtain ⟨d, info, hints⟩ := i
    by_cases hif : ∃ c th el, d = .ifAnnotation c th el
    · obtain ⟨c, th, el, rfl⟩ := hif
      simp [relocInstr, relocDesc, Conditions.instrItems_ifAnnotation]
    · have hif' : ¬ ∃ c th el, relocDesc l d = .ifAnnotation c th el := by
        rwa [relocDesc_ifAnnotation]
      have hd : ∀ c th el, d ≠ .ifAnnotation c th el := fun c th el h => hif ⟨c, th, el, h⟩
      have hd' : ∀ c th el, relocDesc l d ≠ .ifAnnotation c th el :=
        fun c th el h => hif' ⟨c, th, el, h⟩
      simp only [relocInstr]
      rw [Conditions.instrItems_mk _ _ _ hd', Conditions.instrItems_mk _ _ _ hd,
        instrChildren_reloc, List.flatMap_map, List.flatMap_eq_nil_iff, List.flatMap_eq_nil_iff]
      apply forall_congr'; intro c; apply imp_congr_right; intro hc
      exact ih (sizeOf c) (hn ▸ Conditions.instrChildren_sizeOf_lt hc) c rfl

/-- The same for a body, given equality up to locations. -/
theorem body_instrItems_nil_of_reloc (l : Loc) (bs ws : List (Instr Loc))
    (h : relocInstrs l bs = relocInstrs l ws) (hw : ws.flatMap Conditions.instrItems = []) :
    bs.flatMap Conditions.instrItems = [] := by
  rw [relocInstrs_eq_map, relocInstrs_eq_map] at h
  rw [List.flatMap_eq_nil_iff] at hw ⊢
  intro b hb
  have hrb : relocInstr l b ∈ ws.map (relocInstr l) := h ▸ List.mem_map_of_mem hb
  obtain ⟨w, hw', hwb⟩ := List.mem_map.1 hrb
  rw [← instrItems_reloc_nil l b, ← hwb, instrItems_reloc_nil]
  exact hw w hw'

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBoundShellReloc
