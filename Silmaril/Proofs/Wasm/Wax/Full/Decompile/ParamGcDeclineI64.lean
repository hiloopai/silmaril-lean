module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerDriverI64.Defs
public import Silmaril.Wasm.Wax.Full.Elab.GC.Defs

@[expose] public section

/-! # Proofs: the production gc lane declines the generated `i64` literal cast -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GcDeclineI64

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab Silmaril.Wasm.Wax.Full.Decompile.Param

theorem resolveValType_i64 (env : ModuleEnv) (loc : Loc) (s : State) :
    resolveValType loc .i64 env s = .ok (⟨.i64, none⟩, s) := by
  unfold resolveValType
  cases env.aliases.length <;> rfl

theorem gcLane_decline_i64Lit (h : Hooks) (env : ModuleEnv) (st : State) (b : BitVec 64)
    (lo lop li lc : Loc)
    (hclaim : GC.claim? (GC.GCEnv.ofModuleEnv env false) h.elabInstr (i64LitAt b lo lop li lc) =
      none) :
    (((GC.lane false).run h (i64LitAt b lo lop li lc)).run env).run st = .ok (none, st) := by
  have hr : ∀ s : State, resolveValType lc .i64 env s = .ok (⟨.i64, none⟩, s) :=
    resolveValType_i64 env lc
  have hnh : (intLitAt64 b lo lop li).desc ≠ .hole := by
    unfold intLitAt64; split <;> simp [Instr.desc]
  unfold i64LitAt at hclaim ⊢
  generalize intLitAt64 b lo lop li = v at hclaim hnh ⊢
  obtain ⟨d, iv, hv⟩ := v
  simp only [Instr.desc] at hnh
  simp only [GC.lane, GC.laneWith, GC.memoryReceiver?, GC.arrayMethod?, GC.elab?,
    GC.elabBranch?, GC.refTarget, Instr.desc, Instr.info]
  simp [ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind, read, readThe, MonadReader.read,
    MonadReaderOf.read, ReaderT.read, pure, ReaderT.pure, StateT.pure, Except.pure, Except.bind, hr,
    hclaim]

theorem claim_i64Lit (G : GC.GCEnv) (recur : GC.Recur) (b : BitVec 64) (lo lop li lc : Loc) :
    GC.claim? G recur (i64LitAt b lo lop li lc) = none := by
  simp [GC.claim?, i64LitAt, GC.constructForm, Instr.desc]

theorem gcLane_decline_i64Lit_uncond (h : Hooks) (env : ModuleEnv) (st : State) (b : BitVec 64)
    (lo lop li lc : Loc) :
    (((GC.lane false).run h (i64LitAt b lo lop li lc)).run env).run st = .ok (none, st) :=
  gcLane_decline_i64Lit h env st b lo lop li lc (claim_i64Lit _ _ b lo lop li lc)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GcDeclineI64
