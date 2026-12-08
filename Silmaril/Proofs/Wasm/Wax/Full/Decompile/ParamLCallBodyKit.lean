module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerBody.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerBridge.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBodyElab.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabInt.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeCode.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Defs

set_option linter.unusedSimpArgs false

@[expose] public section

/-! # Proofs: lowering and relocation helpers for the `LCall` bodies

Restatements, for this topic's own use, of helper lemmas proved inside other topics' proof
modules (`ParamKTreesLowerBody`, `ParamKTreesLowerBridge`, `ParamKTreesBodyElab`,
`ParamDLowerAt`, `ParamBoundModuleReloc`, `ParamOpTreeCode`), which are not part of those
topics' public headers. Statements and proofs follow the originals.

* Hints: `hints_eq_empty`, `isEmpty_of_relocHints`, `hints_of_reloc`, `hints_isEmpty_of_reloc`.
* Literals: `valType_cell`, `litTyped_i32`, `litTyped_i64`, `core_of_reloc`, `lit_of_reloc`.
* Lists: `relocInstrs_eq_map`, `split_map_eq`, `forall₂_of_map_eq`, `forall₂_map_flip`,
  `mapM_singleton`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallBodyKit

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

variable {t : Silmaril.Wasm.IntType}

/-- Empty hints are the default hints. -/
theorem hints_eq_empty (h : Hints) (hh : Lower.Hints.isEmpty h = true) : h = {} := by
  obtain ⟨b, f, t⟩ := h
  simp only [Lower.Hints.isEmpty, Bool.and_eq_true, Option.isNone_iff_eq_none] at hh
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hh
  rfl

theorem isEmpty_of_relocHints (l : Loc) (h : Hints) (e : relocHints l h = relocHints l {}) :
    Lower.Hints.isEmpty h = true := by
  obtain ⟨b, f, g⟩ := h
  simp only [relocHints, Option.map_none, Hints.mk.injEq, Option.map_eq_none_iff] at e
  simp [Lower.Hints.isEmpty, e.1, e.2.1, e.2.2]

theorem natAbs_eq (z : Int) (h : z < 0) : z.natAbs = (-z).toNat := by omega

theorem natAbs_eq' (z : Int) (h : ¬ z < 0) : z.natAbs = z.toNat := by omega

/-- A cell of the subtree's range holds `ival t`'s value type. -/
theorem valType_cell (T : Typing) (base : Nat) (hi : StoreInv T.store base (kVal t)) (c : Nat)
    (hb : base ≤ c) (hc : c < T.store.nodes.size) (s : InstrDesc Annot) (lo : Loc) (h : Hints) :
    T.valType? (.mk s (annot #[c] lo) h) = some (ival t) := by
  have hfb := find_bounds T.store base (kVal t) hi c hb hc
  have hcells : (Instr.mk s (annot #[c] lo) h : TypedInstr).info.cells = #[c] := rfl
  simp only [Typing.valType?, Typing.types, hcells]
  cases t <;> simp [Typing.unpack, hfb.2.2, ival, InferredType.default?, kVal, Convert.numType]

theorem litTyped_i32 (b : BitVec 32) (lo lop li : Loc) (k : Nat) :
    litTypedOf (litCoreAt b.toInt lo lop li) k =
      typedIntLit b ⟨.neg, lop⟩ (annot #[k] lo) (annot #[k] li) {} {} := by
  unfold litCoreAt typedIntLit typedIntLeaf
  by_cases hb : b.toInt < 0
  · simp [hb, litTypedOf, natAbs_eq _ hb]
  · simp [hb, litTypedOf, natAbs_eq' _ hb]

theorem litTyped_i64 (b : BitVec 64) (lo lop li lc : Loc) (k : Nat) :
    litTypedOf (.mk (.cast (litCoreAt b.toInt lo lop li) (.ascribed .i64)) lc {}) k =
      typedI64Lit b ⟨.neg, lop⟩ (annot #[k] lo) (annot #[k] li) (annot #[k + 1] lc) {} {}
        {} := by
  unfold litCoreAt typedI64Lit typedI64Inner typedI64Leaf
  by_cases hb : b.toInt < 0
  · simp [hb, litTypedOf, natAbs_eq _ hb]
  · simp [hb, litTypedOf, natAbs_eq' _ hb]

theorem hints_of_reloc {l : Loc} {h : Hints} (e : relocHints l h = relocHints l {}) : h = {} := by
  rcases h with ⟨b, f, tg⟩
  simp only [relocHints, Option.map_none] at e
  simp only [Hints.mk.injEq, Option.map_eq_none_iff] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  rfl

theorem core_of_reloc (l : Loc) (z : Int) (i : Instr Loc)
    (h : relocInstr l i = relocInstr l (signed (decide (z < 0)) (.int (toString z.natAbs)))) :
    ∃ lo lop li, i = litCoreAt z lo lop li := by
  obtain ⟨d, info, hints⟩ := i
  by_cases hz : z < 0
  · simp only [signed, hz, decide_true, ↓reduceIte] at h
    cases d <;> simp [relocInstr, relocDesc, Convert.mk, Instr.noLoc, Instr.ofDesc] at h
    rename_i op a
    obtain ⟨⟨hop, ha⟩, hh⟩ := h
    obtain ⟨ad, ali, ah⟩ := a
    cases ad <;> simp [relocInstr, relocDesc] at ha
    obtain ⟨rfl, hah⟩ := ha
    obtain ⟨od, ol⟩ := op
    simp only [relocLocated, Convert.L, Located.noLoc, Located.mk.injEq] at hop
    obtain ⟨rfl, -⟩ := hop
    refine ⟨info, ol, ali, ?_⟩
    rw [hints_of_reloc hh, hints_of_reloc hah]
    simp [litCoreAt, hz]
  · simp only [signed, hz, decide_false, Bool.false_eq_true, ↓reduceIte] at h
    cases d <;> simp [relocInstr, relocDesc, Convert.mk, Instr.noLoc, Instr.ofDesc] at h
    obtain ⟨rfl, hh⟩ := h
    refine ⟨info, info, info, ?_⟩
    rw [hints_of_reloc hh]
    simp [litCoreAt, hz]

theorem lit_of_reloc (l : Loc) (b : BitVec t.width) (i : Instr Loc)
    (h : relocInstr l i = relocInstr l (litWax t b)) :
    ∃ lo lop li lc, i = kLitAt t b lo lop li lc := by
  cases t with
  | i32 =>
    obtain ⟨lo, lop, li, rfl⟩ := core_of_reloc l b.toInt i h
    exact ⟨lo, lop, li, lo, rfl⟩
  | i64 =>
    obtain ⟨d, info, hints⟩ := i
    simp only [litWax, ascribed] at h
    cases d <;> simp [relocInstr, relocDesc, Convert.mk, Instr.noLoc, Instr.ofDesc] at h
    rename_i v typ
    obtain ⟨⟨hv, htyp⟩, hh⟩ := h
    obtain ⟨lo, lop, li, rfl⟩ := core_of_reloc l b.toInt v hv
    cases typ <;> simp [relocCastType] at htyp
    rename_i vt
    cases vt <;> simp [relocValType] at htyp
    refine ⟨lo, lop, li, info, ?_⟩
    rw [hints_of_reloc hh]
    rfl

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

theorem mapM_singleton (f : TypedInstr → Lower.LowerM (List Target.TInstr)) (x : TypedInstr)
    (T : Typing) (st : Lower.LState) (r : List Target.TInstr)
    (h : ((f x).run T).run st = .ok (r, st)) :
    (([x].mapM f).run T).run st = .ok ([r], st) := by
  simp only [ReaderT.run, StateT.run] at h
  simp [List.mapM_cons, List.mapM_nil, ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind,
    Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, h]

/-- A relocation-equal instruction whose target carries the default hints has empty hints. -/
theorem hints_isEmpty_of_reloc {l : Loc} {i : Instr Loc} {d : InstrDesc Loc}
    (H : relocInstr l i = relocInstr l (Convert.mk d)) : Lower.Hints.isEmpty i.hints = true := by
  cases i with
  | mk d' li h =>
    simp only [relocInstr, Convert.mk, Instr.noLoc] at H
    injection H with _ _ hh
    exact isEmpty_of_relocHints l h hh

theorem mapM_cons_ok (f : TypedInstr → Lower.LowerM (List Target.TInstr)) (x : TypedInstr)
    (xs : List TypedInstr) (T : Typing) (st : Lower.LState) (r : List Target.TInstr)
    (rs : List (List Target.TInstr))
    (h : ((f x).run T).run st = .ok (r, st)) (hs : ((xs.mapM f).run T).run st = .ok (rs, st)) :
    (((x :: xs).mapM f).run T).run st = .ok (r :: rs, st) := by
  simp only [ReaderT.run, StateT.run] at h hs
  simp [List.mapM_cons, ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind,
    Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, h, hs]

theorem mapM_append_ok (f : TypedInstr → Lower.LowerM (List Target.TInstr))
    (xs ys : List TypedInstr) (T : Typing) (st st1 st2 : Lower.LState)
    (rs1 rs2 : List (List Target.TInstr))
    (h1 : ((xs.mapM f).run T).run st = .ok (rs1, st1))
    (h2 : ((ys.mapM f).run T).run st1 = .ok (rs2, st2)) :
    (((xs ++ ys).mapM f).run T).run st = .ok (rs1 ++ rs2, st2) := by
  simp only [ReaderT.run, StateT.run] at h1 h2
  simp [List.mapM_append, ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind,
    Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, h1, h2]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallBodyKit
