module

public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Sequence.Defs
public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Typing.Thms
import Silmaril.Proofs.Wasm.Wax.Full.FragmentLowerScalarSequence

@[expose] public section

/-! # Statement sequencing keeps settled cells: theorems

* `seqWith_frame`: **the sequencing frame lemma.** The production statement sequencer
  `Elab.seqWith` frames the store whenever each statement does, for every scope invariant `P`
  that ignores the fields the sequencer saves and restores, and survives framing.
  - The hypothesis is per statement, and in check position per trailing statement.
  - It holds for any `initial` stack, holes and block parameters. The `fresh` cells the sequencer
    makes for them are frames.
* `elabAt_scalar_keeps`: a scalar statement keeps `FrameKeep (EnvOk Γ)`.
* `elabSeqWith_scalar_frame`: so a sequence of scalar statements (`Elab.elabSeqWith`) frames
  the store.
* `envOk_frame`, `settled_frame`: the scope invariant and settled trees survive framing.
* `settled_after`: a `Settled` tree stays `Settled` through any framing computation, such as
  later statements (`settled_after_seq`).

**Counterexample to a universal statement.** Not every statement keeps the frame. For a
reference local `x` of an `eq` subtype, `x == null` goes to the GC lane's `Elab.refEq?`, which
merges `x`'s settled cell with the `null` cell at `.null`: the cell is no longer a value type.
The frame is therefore a per-statement hypothesis of `seqWith_frame`, not a theorem about every
statement.
-/

namespace Silmaril.Wasm.Wax.Full.Fragment

open Silmaril.Wasm Silmaril.Wasm.Wax.Full.Elab

/-- **The sequencing frame lemma**: `Elab.seqWith` frames the store if each statement keeps
`FrameKeep P`. `P` must not depend on the fields the sequencer saves and restores (`hPmod`)
and must survive framing (`hPframe`, for the `fresh` cells of holes and block parameters). -/
theorem seqWith_frame (P : State → Prop)
    (hPmod : ∀ σ σ' : State, σ'.store = σ.store → σ'.locals = σ.locals →
      σ'.uninit = σ.uninit → P σ → P σ')
    (hPframe : ∀ (σ : State) (S' : Store), P σ → Frame σ.store S' → P { σ with store := S' })
    (recur : Instr Loc → ElabM TypedInstr) (body : List (Instr Loc))
    (hrec : ∀ j ∈ body, Keeps (FrameKeep P) (recur j))
    (trailing : Option (IValType × (IValType → Instr Loc → ElabM TypedInstr)))
    (htr : ∀ t ck, trailing = some (t, ck) → ∀ j ∈ body, Keeps (FrameKeep P) (ck t j))
    (initial : Array Cell) {env : ModuleEnv} {σ σ' : State}
    {res : List TypedInstr × Array Cell × Bool} (hP : P σ)
    (h : seqWith recur body trailing initial env σ = .ok (res, σ')) :
    Frame σ.store σ'.store :=
  Proofs.Seq.seqWith_frame P hPmod hPframe recur body hrec trailing htr initial env σ σ' res hP h

/-- `EnvOk` survives framing the store. -/
theorem envOk_frame {Γ : ScalarLocals} {σ : State} {S' : Store} (h : EnvOk Γ σ)
    (hf : Frame σ.store S') : EnvOk Γ { σ with store := S' } := Proofs.Seq.envOk_frame h hf

/-- `Settled` survives framing the store. -/
theorem settled_frame {S S' : Store} {Γ : ScalarLocals} (hf : Frame S S') {e : Wax.Instr}
    {τ : TypedInstr} (h : Settled S Γ e τ) : Settled S' Γ e τ := Proofs.Seq.settled_frame hf e τ h

/-- A scalar statement keeps `EnvOk Γ` and frames the store. -/
theorem elabAt_scalar_keeps (cfg : Config) {Γ : ScalarLocals} {j : Instr Loc}
    (hj : ScalarStmt Γ j) : Keeps (FrameKeep (EnvOk Γ)) (elabWith cfg j) :=
  Proofs.Seq.elab_scalar_keeps cfg Γ j hj

/-- A sequence of scalar statements, elaborated by the production `Elab.elabSeqWith` in a scope
satisfying `EnvOk Γ`, frames the store. -/
theorem elabSeqWith_scalar_frame (cfg : Config) {Γ : ScalarLocals} {body : List (Instr Loc)}
    (hbody : ∀ j ∈ body, ScalarStmt Γ j) {menv : ModuleEnv} {σ σ' : State}
    {res : List TypedInstr × Array Cell × Bool} (henv : EnvOk Γ σ)
    (h : elabSeqWith cfg body menv σ = .ok (res, σ')) : Frame σ.store σ'.store :=
  seqWith_frame (EnvOk Γ) (Proofs.Seq.envOk_mod Γ) (fun _ _ h hf => envOk_frame h hf)
    (elabWith cfg) body (fun j hj => elabAt_scalar_keeps cfg (hbody j hj)) none
    (fun _ _ h => nomatch h) #[] henv h

/-- A `Settled` tree stays `Settled` through any computation that keeps the frame. -/
theorem settled_after {α : Type} {P : State → Prop} {m : ElabM α} (hm : Keeps (FrameKeep P) m)
    {Γ : ScalarLocals} {e : Wax.Instr} {τ : TypedInstr} {menv : ModuleEnv} {σ σ' : State}
    {a : α} (hP : P σ) (hs : Settled σ.store Γ e τ) (h : m menv σ = .ok (a, σ')) :
    Settled σ'.store Γ e τ :=
  settled_frame (hm menv σ a σ' h hP).2 hs

/-- **Settled cells keep their types through later statements.** Elaborate a scalar
expression `e`, then a sequence `rest` of scalar statements, with the production elaborator:
`e`'s tree is still `Settled`, and so `TypedAs`, at the final store. -/
theorem settled_after_seq (cfg : Config) {Γ : ScalarLocals} (l : Loc) {e : Wax.Instr}
    {c : List Silmaril.Wasm.Instr} {k : Scalar} (he : scalarCode Γ e = some (c, k))
    (hn : scalarDepth e < dispatchFuel) {rest : List (Instr Loc)}
    (hrest : ∀ j ∈ rest, ScalarStmt Γ j) {menv : ModuleEnv} {σ : State} (henv : EnvOk Γ σ) :
    ∃ τ S', elabWith cfg (embedInstr l e) menv σ = .ok (τ, { σ with store := S' }) ∧
      ∀ res σ', elabSeqWith cfg rest menv { σ with store := S' } = .ok (res, σ') →
        Settled σ'.store Γ e τ ∧ ∀ info, TypedAs ⟨σ'.store, info⟩ Γ e τ := by
  obtain ⟨τ, S', hrun, hset, hF⟩ := elabAt_scalar_settled cfg menv l he hn henv
  refine ⟨τ, S', hrun, fun res σ' h => ?_⟩
  have hF' := elabSeqWith_scalar_frame cfg hrest (envOk_frame henv hF) h
  have hs : Settled σ'.store Γ e τ := settled_frame hF' hset
  exact ⟨hs, fun info => settled_typedAs info hs⟩

end Silmaril.Wasm.Wax.Full.Fragment
