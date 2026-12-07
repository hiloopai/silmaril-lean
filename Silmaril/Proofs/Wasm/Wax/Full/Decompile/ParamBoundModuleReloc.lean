module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundModuleReloc.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstReloc.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeCode.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabInt.Defs
public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Entry.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerFuncOwner.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Thms

@[expose] public section

/-! # Proofs: relocation of the two-parameter `run` module

* `boundModuleAstAt_of_reloc` inverts a module relocation-equal to `boundModuleAst t ws`, as
  `constAstAt_of_reloc` does for the constant template, with the shared `ConstReloc` inversions
  (value types, hints, the `"run"` string). The shell is `boundModuleAstAt t ls bs` for some `ls`,
  and the body `bs` is only relocation-equal to `ws`. `reloc_bound_of` is the converse.
* `lowerEntry_at`: lowering starts from the same state for every signature location.
* `noHints_of_reloc`: a body relocation-equal to a rotation-free `e.wax` carries no hints. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BoundModuleRelocP

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

theorem boundModuleAstAt_dummy (t : Silmaril.Wasm.IntType) (ws : List (Instr Loc)) :
    boundModuleAstAt t .dummy ws = boundModuleAst t ws := rfl

theorem vt_reloc (l : Loc) (t : Silmaril.Wasm.IntType) :
    relocValType l (Convert.numType (.int t)) = Convert.numType (.int t) := by
  cases t <;> rfl

theorem vt_inv {l : Loc} {t : Silmaril.Wasm.IntType} {v : ValType}
    (H : relocValType l v = Convert.numType (.int t)) : v = Convert.numType (.int t) :=
  ConstReloc.valType_inv (by cases t <;> simp [Convert.numType]) H

theorem boundModuleAstAt_of_reloc (l : Loc) (t : Silmaril.Wasm.IntType) (ws : List (Instr Loc))
    {p : Module Loc} (H : relocModule l p = relocModule l (boundModuleAst t ws)) :
    ∃ ls bs, p = boundModuleAstAt t ls bs ∧ relocInstrs l bs = relocInstrs l ws := by
  rcases p with _ | ⟨⟨d1, l1⟩, _ | ⟨⟨d2, l2⟩, _ | ⟨f3, p⟩⟩⟩ <;>
    simp only [relocModule, relocLocatedFields, relocLocatedField, boundModuleAst, reduceCtorEq,
      List.cons.injEq, Located.mk.injEq, and_false, List.nil_eq, Convert.L, Located.noLoc] at H
  obtain ⟨⟨h1, -⟩, ⟨h2, -⟩, -⟩ := H
  cases d1 <;> simp only [relocField, reduceCtorEq, ModuleField.type_.injEq] at h1
  cases d2 <;> simp only [relocField, reduceCtorEq] at h2
  rename_i r x ty sg bd as
  obtain ⟨lb, body⟩ := bd
  simp only [ModuleField.func.injEq, Prod.mk.injEq] at h2
  obtain ⟨hx, ht, hs, ⟨hlb, hbody⟩, has⟩ := h2
  -- the type field
  simp only [relocRecType, List.map_cons, List.map_nil, List.map_eq_singleton_iff] at h1
  obtain ⟨⟨⟨⟨tn, tl⟩, st⟩, le⟩, rfl, he⟩ := h1
  simp only [relocIdent, Located.mk.injEq, Prod.mk.injEq, Convert.ident, Convert.L,
    Located.noLoc] at he
  obtain ⟨⟨⟨rfl, -⟩, hst⟩, -⟩ := he
  obtain ⟨sty, ssup, sfin, sdesc, sdes⟩ := st
  simp only [relocSubType, SubType.mk.injEq, Option.map_none, Option.map_eq_none_iff] at hst
  obtain ⟨hct, rfl, rfl, rfl, rfl⟩ := hst
  cases sty <;> simp only [relocCompType, reduceCtorEq, CompType.func.injEq] at hct
  rename_i tsg
  obtain ⟨tps, trs⟩ := tsg
  simp only [relocFuncType, FuncType.mk.injEq, List.map_cons, List.map_nil] at hct
  obtain ⟨hps, hrs⟩ := hct
  rcases tps with _ | ⟨⟨⟨q0, v0⟩, p0⟩, _ | ⟨⟨⟨q1, v1⟩, p1⟩, _ | _⟩⟩ <;>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq, and_false,
      List.nil_eq, Located.mk.injEq, Prod.mk.injEq, Option.map_none, Option.map_eq_none_iff]
      at hps
  simp only [vt_reloc, and_true] at hps
  obtain ⟨⟨rfl, hv0⟩, rfl, hv1⟩ := hps
  rw [vt_inv hv0, vt_inv hv1]
  rcases trs with _ | ⟨r0, _ | _⟩ <;>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq, and_false,
      List.nil_eq, and_true] at hrs
  rw [vt_reloc] at hrs
  rw [vt_inv hrs]
  -- the function field
  obtain ⟨xn, xl⟩ := x
  simp only [relocIdent, Located.mk.injEq, Convert.ident, Convert.L, Located.noLoc] at hx
  obtain ⟨rfl, -⟩ := hx
  cases ty with
  | none => simp at ht
  | some ty =>
  obtain ⟨tn', tl'⟩ := ty
  simp only [Option.map_some, Option.some.injEq, relocIdent, Located.mk.injEq, Convert.ident,
    Convert.L, Located.noLoc] at ht
  obtain ⟨rfl, -⟩ := ht
  cases lb with
  | some _ => simp at hlb
  | none =>
  cases sg with
  | none => simp at hs
  | some sg =>
  simp only [Option.map_some, Option.some.injEq] at hs
  obtain ⟨sps, srs⟩ := sg
  simp only [relocFuncType, FuncType.mk.injEq, List.map_cons, List.map_nil] at hs
  obtain ⟨hps, hrs⟩ := hs
  rcases sps with _ | ⟨⟨⟨q0, v0⟩, s0⟩, _ | ⟨⟨⟨q1, v1⟩, s1⟩, _ | _⟩⟩ <;>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq, and_false,
      List.nil_eq, Located.mk.injEq, Prod.mk.injEq] at hps
  simp only [vt_reloc, and_true] at hps
  obtain ⟨⟨hq0, hv0⟩, hq1, hv1⟩ := hps
  rw [vt_inv hv0, vt_inv hv1]
  cases q0 with
  | none => simp at hq0
  | some q0 =>
  cases q1 with
  | none => simp at hq1
  | some q1 =>
  obtain ⟨q0n, q0l⟩ := q0
  obtain ⟨q1n, q1l⟩ := q1
  simp only [Option.map_some, Option.some.injEq, relocIdent, Located.mk.injEq, Convert.ident,
    Convert.L, Located.noLoc] at hq0 hq1
  obtain ⟨rfl, -⟩ := hq0
  obtain ⟨rfl, -⟩ := hq1
  rcases srs with _ | ⟨r0, _ | _⟩ <;>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq, and_false,
      List.nil_eq, and_true] at hrs
  rw [vt_reloc] at hrs
  rw [vt_inv hrs]
  -- the attribute
  simp only [List.map_cons, List.map_nil, List.map_eq_singleton_iff] at has
  obtain ⟨⟨an, av, ag, asp⟩, rfl, ha⟩ := has
  simp only [Convert.stringAttr, relocAttribute, Attribute.mk.injEq, Option.map_none,
    Option.map_eq_none_iff] at ha
  obtain ⟨rfl, hv, rfl, -⟩ := ha
  cases av with
  | none => simp [relocOptInstr] at hv
  | some v =>
  simp only [relocOptInstr, Option.some.injEq] at hv
  have hv' : relocInstr l v = .mk (.string none "run".toUTF8.toList) l {} := by rw [hv]; rfl
  obtain ⟨lv, rfl⟩ := ConstReloc.string_inv hv'
  exact ⟨⟨l1, le, tl, p0, p1, l2, xl, tl', s0, s1, q0l, q1l, lv, asp⟩, body, rfl, hbody⟩

theorem lowerEntry_at (t : Silmaril.Wasm.IntType) (ls : BoundLocs) :
    Fragment.lowerEntry none (boundSigAt t ls).params =
      Fragment.lowerEntry none (treeSign t).params := rfl

theorem reloc_bound_of (l : Loc) (t : Silmaril.Wasm.IntType) (ls : BoundLocs)
    (bs ws : List (Instr Loc)) (h : relocInstrs l bs = relocInstrs l ws) :
    relocModule l (boundModuleAstAt t ls bs) = relocModule l (boundModuleAst t ws) := by
  simp only [relocModule, relocLocatedFields, relocLocatedField, boundModuleAstAt, boundModuleAst,
    relocField, h]
  cases t <;> rfl

theorem hints_of_reloc {l : Loc} {i : Instr Loc} {d : InstrDesc Loc}
    (H : relocInstr l i = relocInstr l (Convert.mk d)) : Lower.Hints.isEmpty i.hints = true := by
  cases i with
  | mk d' li h =>
    simp only [relocInstr, Convert.mk, Instr.noLoc] at H
    injection H with _ _ hh
    have : h = {} := ConstReloc.hints_inv (by rw [hh]; rfl)
    subst this; rfl

theorem noHints_of_reloc (l : Loc) : ∀ (e : OpTree) (i : Instr Loc), e.NoRot →
    relocInstr l i = relocInstr l e.wax → e.NoHints i
  | .param k, .mk d li h, _, H => hints_of_reloc (i := .mk d li h) H
  | .bin o a b, .mk d li h, ⟨h1, h2, ha, hb⟩, H => by
    have hh := hints_of_reloc (i := .mk d li h) (d := (OpTree.bin o a b).wax.desc) (by
      rw [H]; cases o <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl)
    have H' := H
    cases o <;> try (first | exact absurd rfl h1 | exact absurd rfl h2)
    all_goals
      simp only [OpTree.wax, binBody, Convert.intBinOp, Convert.mk, Instr.noLoc, relocInstr] at H'
      injection H' with hd _ _
      revert hd
      cases d <;> intro hd <;> simp only [relocDesc, reduceCtorEq] at hd
      injection hd with _ hA hB
      exact ⟨hh, noHints_of_reloc l a _ ha hA, noHints_of_reloc l b _ hb hB⟩

theorem sameUpToLoc_iff (t : Silmaril.Wasm.IntType) (ws : List (Instr Loc)) (p : Module Loc) :
    SameUpToLoc p (boundModuleAst t ws) ↔
      ∃ ls bs, p = boundModuleAstAt t ls bs ∧ relocInstrs ⟨0, 0⟩ bs = relocInstrs ⟨0, 0⟩ ws := by
  constructor
  · exact boundModuleAstAt_of_reloc _ t ws
  · rintro ⟨ls, bs, rfl, h⟩
    exact reloc_bound_of _ t ls bs ws h

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BoundModuleRelocP
