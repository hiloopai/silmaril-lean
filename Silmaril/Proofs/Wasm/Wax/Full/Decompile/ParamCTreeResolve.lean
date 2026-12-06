module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeResolve

@[expose] public section

/-! # Proofs: production `resolveToCore` on every lowered constant-tree module

The structure is that of `ParamOpTreeResolve`, which supplies the append lemmas for each body
traversal, the literal local names, and the empty-body base module and payload. Each induction
gains one constant case:

* sugar expansion, its check, `detachHints`, and the `declareRefs` and `labelNames` scans treat
  `t.const` as a plain instruction;
* `Resolve.const` reads `Literal.intSpelling b` back as `b.toNat` (`intBits_intSpelling`, at width
  32 or 64), giving the binary constant `bconst t b`;
* `Bridge.toCoreInstrs` maps `bconst t b` back to `t.const b` (`toUInt32_toNat_toBitVec` and its
  `UInt64` analogue `toUInt64_toNat_toBitVec`).
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeResolve

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeResolve

theorem toUInt64_toNat_toBitVec (b : BitVec 64) : b.toNat.toUInt64.toBitVec = b := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.toUInt64]

/-- The resolved (binary) constant. -/
def bconst : (t : Silmaril.Wasm.IntType) → BitVec t.width → Target.BConst
  | .i32, b => .i32 b.toNat.toUInt32
  | .i64, b => .i64 b.toNat.toUInt64

/-- The resolved (binary-spelling) body. -/
def cbcode {t : Silmaril.Wasm.IntType} : CTree t → List Target.BInstr
  | .param k => [.localGet k.val]
  | .lit b => [.const (bconst t b)]
  | .bin o a b => cbcode a ++ cbcode b ++ [.binOp (tnum t o)]

theorem const_i32 (b : BitVec 32) :
    Resolve.const (.i32 (Literal.intSpelling b)) = .ok (.i32 b.toNat.toUInt32) := by
  simp [Resolve.const, Literal.intBits_intSpelling (N := 32) (by decide) b, bind, Except.bind,
    pure, Except.pure]

theorem const_i64 (b : BitVec 64) :
    Resolve.const (.i64 (Literal.intSpelling b)) = .ok (.i64 b.toNat.toUInt64) := by
  simp [Resolve.const, Literal.intBits_intSpelling (N := 64) (by decide) b, bind, Except.bind,
    pure, Except.pure]

theorem const_tconst (t : Silmaril.Wasm.IntType) (b : BitVec t.width) :
    Resolve.const (tconst t b) = .ok (bconst t b) := by
  cases t
  · exact const_i32 b
  · exact const_i64 b

theorem toCore_const_i32 (b : BitVec 32) :
    Bridge.toCoreInstrs [.const (.i32 b.toNat.toUInt32)] = .ok [.intConst .i32 b] := by
  simp only [Bridge.toCoreInstrs, Bridge.toCoreInstr]
  rw [toUInt32_toNat_toBitVec]; rfl

theorem toCore_const_i64 (b : BitVec 64) :
    Bridge.toCoreInstrs [.const (.i64 b.toNat.toUInt64)] = .ok [.intConst .i64 b] := by
  simp only [Bridge.toCoreInstrs, Bridge.toCoreInstr]
  rw [toUInt64_toNat_toBitVec]; rfl

theorem sugar_ctcode {t : Silmaril.Wasm.IntType} : ∀ c : CTree t,
    SugarExpand.instrs c.tcode = c.tcode
  | .param k => rfl
  | .lit b => rfl
  | .bin o a b => by
    simp only [CTree.tcode, sugar_instrs_append, sugar_ctcode a, sugar_ctcode b]
    rfl

theorem check_ctcode {t : Silmaril.Wasm.IntType} : ∀ c : CTree t,
    SugarExpand.checkInstrs c.tcode = .ok ()
  | .param k => rfl
  | .lit b => rfl
  | .bin o a b => by
    simp only [CTree.tcode, check_append, check_ctcode a, check_ctcode b]
    rfl

theorem resolve_ctcode {t : Silmaril.Wasm.IntType} (env : Resolve.Env)
    (hl : env.locals = #[some "x_0", some "x_1"]) :
    ∀ (c : CTree t) (st : Resolve.TypeUses),
      (Resolve.instrs env [] c.tcode).run st = .ok (cbcode c, st)
  | .param k, st => by
    obtain ⟨k, hk⟩ := k
    match k, hk with
    | 0, _ =>
      simp only [CTree.tcode, cbcode, localName_zero, Resolve.instrs, Resolve.instr,
        Resolve.plain, hl]
      rfl
    | 1, _ =>
      simp only [CTree.tcode, cbcode, localName_one, Resolve.instrs, Resolve.instr,
        Resolve.plain, hl]
      rfl
  | .lit b, st => by
    simp only [CTree.tcode, cbcode, Resolve.instrs, Resolve.instr, Resolve.plain, const_tconst]
    rfl
  | .bin o a b, st => by
    have hb : Resolve.instrs env [] b.tcode st = .ok (cbcode b, st) := resolve_ctcode env hl b st
    have hop : Resolve.instrs env [] [Target.Instr.binOp (tnum t o)] st =
        .ok ([.binOp (tnum t o)], st) := rfl
    simp only [CTree.tcode, resolve_append, StateT.run_bind, resolve_ctcode env hl a st]
    simp only [bind, Except.bind, pure, Except.pure, StateT.pure, StateT.run, hb, hop, cbcode,
      List.append_assoc]

theorem detach_cbcode {t : Silmaril.Wasm.IntType} : ∀ (c : CTree t) (n : Nat),
    Target.detachList (cbcode c) n = (cbcode c, n + (cbcode c).length, [])
  | .param k, n => rfl
  | .lit b, n => rfl
  | .bin o a b, n => by
    simp only [cbcode, detach_append, detach_cbcode a, detach_cbcode b]
    simp [Target.detachList, Target.detachInstr]
    omega

theorem preorder_ctcode {t : Silmaril.Wasm.IntType} : ∀ c : CTree t,
    Target.preorderList c.tcode = c.tcode
  | .param k => rfl
  | .lit b => rfl
  | .bin o a b => by
    simp only [CTree.tcode, preorder_append, preorder_ctcode a, preorder_ctcode b]
    rfl

theorem mem_ctcode {t : Silmaril.Wasm.IntType} : ∀ (c : CTree t), ∀ i ∈ c.tcode,
    (∃ x, i = .localGet x) ∨ (∃ k, i = .const k) ∨ (∃ op, i = .binOp op)
  | .param k, i, h => by simp [CTree.tcode] at h; exact Or.inl ⟨_, h⟩
  | .lit b, i, h => by simp [CTree.tcode] at h; exact Or.inr (Or.inl ⟨_, h⟩)
  | .bin o a b, i, h => by
    simp only [CTree.tcode, List.mem_append, List.mem_singleton] at h
    rcases h with (h | h) | h
    · exact mem_ctcode a i h
    · exact mem_ctcode b i h
    · exact Or.inr (Or.inr ⟨_, h⟩)

theorem filterMap_ctcode {t : Silmaril.Wasm.IntType} (c : CTree t) {β : Type}
    (f : Target.TInstr → Option β) (h1 : ∀ x, f (.localGet x) = none)
    (h2 : ∀ k, f (.const k) = none) (h3 : ∀ op, f (.binOp op) = none) :
    c.tcode.filterMap f = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro i hi
  rcases mem_ctcode c i hi with ⟨x, rfl⟩ | ⟨k, rfl⟩ | ⟨op, rfl⟩
  · exact h1 x
  · exact h2 k
  · exact h3 op

theorem labelNames_ctcode {t : Silmaril.Wasm.IntType} (c : CTree t) :
    Resolve.labelNames c.tcode = [] := by
  unfold Resolve.labelNames
  rw [preorder_ctcode, filterMap_ctcode c _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)]; rfl

theorem refFuncs_ctcode {t : Silmaril.Wasm.IntType} (c : CTree t) :
    Resolve.refFuncs c.tcode = [] := by
  unfold Resolve.refFuncs
  rw [preorder_ctcode, filterMap_ctcode c _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)]

theorem toCore_cbcode {t : Silmaril.Wasm.IntType} : ∀ c : CTree t,
    Bridge.toCoreInstrs (cbcode c) = .ok c.code
  | .param k => by
    obtain ⟨k, hk⟩ := k
    match k, hk with
    | 0, _ => rfl
    | 1, _ => rfl
  | .lit b => by
    cases t
    · exact toCore_const_i32 b
    · exact toCore_const_i64 b
  | .bin o a b => by
    simp only [cbcode, toCore_append, toCore_cbcode a, toCore_cbcode b, CTree.code]
    cases t <;> cases o <;> (try rename_i s; cases s) <;> rfl

theorem expandChecked_ctree (t : Silmaril.Wasm.IntType) (c : CTree t) :
    SugarExpand.expandChecked (ctreeLowered t c) = .ok (ctreeLowered t c) := by
  simp only [SugarExpand.expandChecked, SugarExpand.check, ctreeLowered,
    SugarExpand.check.checkFields, SugarExpand.check.checkField, check_ctcode]
  simp only [bind, Except.bind, pure, Except.pure, SugarExpand.expand, List.map_cons, List.map_nil,
    SugarExpand.field, sugar_ctcode]

theorem detachHints_cbcode {t : Silmaril.Wasm.IntType} (c : CTree t) :
    Target.detachHints (cbcode c) = (cbcode c, []) := by
  simp [Target.detachHints, detach_cbcode]

theorem resolve_pure {t : Silmaril.Wasm.IntType} (c : CTree t) (env : Resolve.Env)
    (h : env.locals = #[some "x_0", some "x_1"]) :
    Resolve.instrs env [] c.tcode = pure (cbcode c) := by
  funext st
  exact resolve_ctcode env h c st

/-- The resolver payload of `ctreeLowered t c`: the empty-body payload with the resolved body. -/
def ctreePayload (t : Silmaril.Wasm.IntType) (c : CTree t) : Target.Module :=
  { basePayload t with code := [{ locals := [], body := cbcode c }] }

theorem module_ctree (t : Silmaril.Wasm.IntType) (c : CTree t) :
    (Resolve.module_ {} (ctreeLowered t c)).map (·.payload) = .ok (ctreePayload t c) := by
  have hprep : Resolve.prepared {} (ctreeLowered t c) = ctreeLowered t c := by
    simp only [Resolve.prepared, ↓reduceIte, Resolve.declareRefs, ctreeLowered]
    simp [refFuncs_ctcode, Resolve.fieldImports]
  unfold Resolve.module_
  simp only [expandChecked_ctree, hprep, bind, Except.bind]
  simp only [ctreeLowered, List.filterMap, List.zipIdx, List.forIn_cons, List.forIn_nil,
    localName_zero, localName_one, labelNames_ctcode, List.replicate_zero, List.map_cons,
    List.map_nil, List.nil_append, List.append_nil]
  simp only [resolve_pure c]
  simp only [stateT_bind_pure, detachHints_cbcode]
  cases t <;> with_unfolding_all rfl

theorem bridge_ctree (t : Silmaril.Wasm.IntType) (c : CTree t) :
    ∃ l, Bridge.toCoreModule (ctreePayload t c) = .ok (treeMod t c.code, l) := by
  have hf : (ctreePayload t c).functions = [0] := by cases t <;> with_unfolding_all rfl
  have hc : (ctreePayload t c).code = [{ locals := [], body := cbcode c }] := rfl
  unfold Bridge.toCoreModule
  rw [hf, hc]
  simp only [Bridge.toCoreFuncs, toCore_cbcode]
  cases t <;> exact ⟨_, by with_unfolding_all rfl⟩

theorem resolveToCore_ctree (t : Silmaril.Wasm.IntType) (c : CTree t) :
    resolveToCore (ctreeLowered t c) = .ok (treeMod t c.code) := by
  have hm := module_ctree t c
  obtain ⟨l, hb⟩ := bridge_ctree t c
  unfold resolveToCore
  cases h : Resolve.module_ {} (ctreeLowered t c) with
  | error err => rw [h] at hm; cases hm
  | ok o =>
    rw [h] at hm
    have hp : o.payload = ctreePayload t c := by simpa [Except.map] using hm
    simp only [bind, Except.bind, hp, hb]
    rfl

theorem tcode_toC (t : Silmaril.Wasm.IntType) : ∀ e : OpTree, (e.toC : CTree t).tcode = e.tcode t
  | .param k => rfl
  | .bin o a b => by simp only [OpTree.toC, CTree.tcode, OpTree.tcode, tcode_toC t a, tcode_toC t b]

theorem ctreeLowered_toC (t : Silmaril.Wasm.IntType) (e : OpTree) :
    ctreeLowered t e.toC = treeLowered t e := by
  simp only [ctreeLowered, treeLowered, tcode_toC]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeResolve
