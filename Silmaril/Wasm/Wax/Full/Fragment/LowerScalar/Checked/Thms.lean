module

public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Checked.Defs
public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Sequence.Thms
import Silmaril.Proofs.Wasm.Wax.Full.FragmentLowerScalarChecked

@[expose] public section

/-! # Scalar statements in check position: theorems

* `checkWith_numeric`: checking a cell settled at a scalar type, against any expected type,
  leaves the state unchanged (or fails).
* `elabCheckedAt_scalar_keeps`: in check position, a scalar statement keeps `EnvOk` and frames
  the store, if each lane's check mode does.
* `gc_elabChecked_none`: the gc check mode declines scalar statements. Its total syntactic guard
  (`GC.constructForm`) rejects them before the partial `GC.construct?` is entered.
* `configWith_checked_keeps`: for the production configuration (`Elab.configWith`), all three
  check modes (control, gc, handlers) decline scalar statements.
* `elabSeqAt_scalar_frame`: with the production configuration, a sequence of scalar statements
  frames the store, also when its trailing statement is checked against a single result
  (`Hooks.elabSeqAt`, as a function body with one result is elaborated).
-/

namespace Silmaril.Wasm.Wax.Full.Fragment

open Silmaril.Wasm Silmaril.Wasm.Wax.Full.Elab

/-- Checking a cell settled at a scalar type only reads the state. -/
theorem checkWith_numeric (hk : Hooks) (loc : Loc) {c : Cell} {k : Scalar} (t : IValType)
    (env : ModuleEnv) {σ σ' : State} {u : PUnit} (hc : CellTy σ.store c k)
    (h : checkWith hk loc c t env σ = .ok (u, σ')) : σ' = σ :=
  Proofs.Checked.checkWith_numeric hk loc t env hc h

/-- A scalar statement in check position keeps `EnvOk Γ` and frames the store, given that each
lane's check mode does. -/
theorem elabCheckedAt_scalar_keeps (cfg : Config) {Γ : ScalarLocals} (l : Loc) {e : Wax.Instr}
    {c : List Silmaril.Wasm.Instr} {k : Scalar} (he : scalarCode Γ e = some (c, k)) {n : Nat}
    (hn : scalarDepth e < n) (t : IValType)
    (hck : ∀ ck ∈ cfg.checked, ∀ hooks,
      Keeps (FrameKeep (EnvOk Γ)) (ck hooks t (embedInstr l e))) :
    Keeps (FrameKeep (EnvOk Γ)) (elabCheckedAt cfg (n + 1) t (embedInstr l e)) :=
  Proofs.Checked.elabChecked_scalar_keeps cfg Γ l he hn t hck

/-- The gc check mode declines scalar statements (its syntactic guard). -/
theorem gc_elabChecked_none (G : GC.GCEnv) (recur : GC.Recur) (t : IValType) (l : Loc)
    {Γ : ScalarLocals} {e : Wax.Instr} {c : List Silmaril.Wasm.Instr} {k : Scalar}
    (he : scalarCode Γ e = some (c, k)) : GC.elabChecked? G recur t (embedInstr l e) = none :=
  Proofs.Checked.gc_elabChecked_none G recur t l he

/-- The production check modes keep any invariant on a scalar statement. -/
theorem configWith_checked_keeps (fr : List (String × String × Bool)) (cd : Bool)
    (P : State → Prop) (t : IValType) (l : Loc) {Γ : ScalarLocals} {e : Wax.Instr}
    {c : List Silmaril.Wasm.Instr} {k : Scalar} (he : scalarCode Γ e = some (c, k)) :
    ∀ ck ∈ (configWith fr cd).checked, ∀ hooks,
      Keeps (FrameKeep P) (ck hooks t (embedInstr l e)) :=
  Proofs.Checked.config_checked_keeps fr cd P t l he

/-- **Sequences with a checked trailing statement.** With the production configuration, a
sequence of scalar statements, elaborated by `elabSeqAt` (whose trailing statement is checked
against `single`), frames the store. -/
theorem elabSeqAt_scalar_frame (fr : List (String × String × Bool)) (cd : Bool)
    {Γ : ScalarLocals} {body : List (Instr Loc)} (hbody : ∀ j ∈ body, CheckedScalarStmt Γ j)
    (single : Option IValType) {menv : ModuleEnv} {σ σ' : State}
    {res : List TypedInstr × Array Cell × Bool} (henv : EnvOk Γ σ)
    (h : (mkHooks (configWith fr cd)).elabSeqAt single body menv σ = .ok (res, σ')) :
    Frame σ.store σ'.store :=
  Proofs.Checked.seqAt_scalar_frame fr cd hbody single henv h

end Silmaril.Wasm.Wax.Full.Fragment
