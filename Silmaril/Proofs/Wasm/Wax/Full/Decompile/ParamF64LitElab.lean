module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatSingleton.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F64LitElab

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

theorem elabAt_float_step (cfg : Config) (s : String) (loc : Loc) (hints : Hints)
    (n : Nat) (env : ModuleEnv) (st : State) :
    ((elabAt cfg (n + 1) (.mk (.float s) loc hints)).run env).run st =
      .ok (.mk (.float s) ⟨#[st.store.nodes.size], loc⟩ hints,
        { st with store := { st.store with nodes := st.store.nodes.push (Node.root (Literal.floatType s)) } }) := by
  rw [elabAt]
  simp only [elabDescWith, Instr.desc, Instr.info, Instr.hints]
  unfold Literal.floatType
  split <;> simp [fresh, bind, ReaderT.bind, StateT.bind, Except.bind,
    pure, ReaderT.pure, StateT.pure, ReaderT.run, StateT.run, get, getThe,
    MonadStateOf.get, StateT.get, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift,
    Store.make] <;> rfl

theorem checkValues_float_to_f64 (cfg : Config) (env : ModuleEnv) (loc : Loc) (s : State)
    (w : InferredType)
    (hs : s.store = { nodes := #[.root (.valtype ⟨.f64, none⟩), .root w] })
    (hw : w = .float ∨ w = .valtype ⟨.f64, none⟩) :
    ((checkValues (mkHooks cfg) loc #[1] #[0]).run env).run s =
      .ok ((), { s with store :=
        { nodes := #[.root (.valtype ⟨.f64, none⟩), .root (.valtype ⟨.f64, none⟩)] } }) := by
  cases s with
  | mk store locals labels returns reachable uninit holes blockArgs seqUninit replayed unfilled =>
    cases hs
    rcases hw with rfl | rfl <;> rfl

theorem floatMag_f64_classifier (b : BitVec 64) :
    Literal.floatType (floatMag 11 52 b.toNat) = .float ∨
      Literal.floatType (floatMag 11 52 b.toNat) = .valtype f64 := by
  by_cases h : Literal.floatType (floatMag 11 52 b.toNat) = .float
  · exact .inl h
  · right
    unfold Literal.floatType at h ⊢
    split at h <;> simp_all

theorem checkValues_floatMag_f64 (cfg : Config) (env : ModuleEnv) (loc : Loc)
    (s : State) (b : BitVec 64)
    (hs : s.store = { nodes := #[.root (.valtype ⟨.f64, none⟩),
      .root (Literal.floatType (floatMag 11 52 b.toNat))] }) :
    ((checkValues (mkHooks cfg) loc #[1] #[0]).run env).run s =
      .ok ((), { s with store :=
        { nodes := #[.root (.valtype ⟨.f64, none⟩), .root (.valtype ⟨.f64, none⟩)] } }) := by
  exact checkValues_float_to_f64 cfg env loc s
    (Literal.floatType (floatMag 11 52 b.toNat)) hs (floatMag_f64_classifier b)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F64LitElab
