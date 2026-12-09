module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstInitElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstFieldAt.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Thms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstInitElab

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile.Param

theorem positive_intType (b : BitVec 32) (hb : 0 ≤ b.toInt) :
    Literal.intType (toString b.toInt.toNat) = .number := by
  apply Silmaril.Wasm.Wax.Full.Decompile.Literal.intType_toString_of_le_i32
  have h1 : b.toInt ≤ 2 ^ (32 - 1) - 1 := BitVec.toInt_le
  omega

theorem negative_intType (b : BitVec 32) (hb : b.toInt < 0) :
    Literal.intType (toString (-b.toInt).toNat) = .number := by
  apply Silmaril.Wasm.Wax.Full.Decompile.Literal.intType_toString_of_le_i32
  have h1 := BitVec.le_toInt (x := b)
  omega

theorem elabAt_succ (cfg : Config) (n : Nat) :
    elabAt cfg (n + 1) = elabDescWith cfg (elabAt cfg n) (elabCheckedAt cfg n) := by
  funext i; rw [elabAt]

theorem checked_int (fr : List (String × String × Bool)) (cd : Bool) (s : String) (lo : Loc)
    (h : Hints) (env : ModuleEnv) (ht : Literal.intType s = .number) :
    ((elabCheckedWith (configWith fr cd) ⟨.i32, none⟩ (.mk (.int s) lo h)).run env).run {} =
      .ok (.mk (.int s) ⟨#[0], lo⟩ h, gConstInitState) := by
  unfold elabCheckedWith
  rw [show Elab.dispatchFuel = 99998 + 1 + 1 from rfl, elabCheckedAt, elabAt_succ]
  simp only [elabCheckedDescWith, elabDescWith, Instr.desc, ht]
  rfl

theorem checked_neg_int (fr : List (String × String × Bool)) (cd : Bool) (s : String)
    (lo lop li : Loc) (h hi : Hints) (env : ModuleEnv) (ht : Literal.intType s = .number) :
    ((elabCheckedWith (configWith fr cd) ⟨.i32, none⟩
        (.mk (.unOp ⟨.neg, lop⟩ (.mk (.int s) li hi)) lo h)).run env).run {} =
      .ok (.mk (.unOp ⟨.neg, lop⟩ (.mk (.int s) ⟨#[0], li⟩ hi)) ⟨#[0], lo⟩ h, gConstInitState) := by
  unfold elabCheckedWith
  rw [show Elab.dispatchFuel = 99998 + 1 + 1 from rfl, elabCheckedAt, elabAt_succ,
    show (99998 : Nat) = 99997 + 1 from rfl, elabAt_succ]
  simp only [elabCheckedDescWith, elabDescWith, Instr.desc, ht]
  rfl

theorem checked_intLitAt (fr : List (String × String × Bool)) (cd : Bool) (b : BitVec 32)
    (lo lop li : Loc) (env : ModuleEnv) :
    ((elabCheckedWith (configWith fr cd) ⟨.i32, none⟩ (intLitAt b lo lop li)).run env).run {} =
      .ok (typedIntLit b ⟨.neg, lop⟩ ⟨#[0], lo⟩ ⟨#[0], li⟩ {} {}, gConstInitState) := by
  unfold intLitAt typedIntLit typedIntLeaf
  by_cases hb : b.toInt < 0
  · simp only [hb, ↓reduceIte]
    exact checked_neg_int fr cd _ lo lop li {} {} env (negative_intType b hb)
  · simp only [hb, ↓reduceIte]
    exact checked_int fr cd _ lo {} env (positive_intType b (by omega))

theorem valType_typedIntLeaf (info : TypeInfo) (b : BitVec 32) (lo li : Loc) :
    Typing.valType? ⟨gConstInitState.store, info⟩ (typedIntLeaf b ⟨#[0], lo⟩ ⟨#[0], li⟩ {} {}) =
      some .i32 := by
  unfold typedIntLeaf
  split <;>
  · unfold Typing.valType? Typing.types
    simp [gConstInitState, Instr.info, Store.get, Store.find, Store.find.go, InferredType.default?, Typing.unpack]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstInitElab
