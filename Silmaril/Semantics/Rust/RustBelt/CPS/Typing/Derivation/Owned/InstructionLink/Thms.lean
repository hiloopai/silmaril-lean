module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.InstructionLink.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

open Iris Iris.ProgramLogic Lifetime

theorem instruction_client_closed {imports ret returnL scope T e localCont L returnTy E}
    (client : InstructionClient imports ret returnL scope T e localCont L returnTy E) : e.Closed scope :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.instruction_client_closed client

/-- Link at the instruction premise of frozen
[`type_let` and `type_seq`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/programs.v#L111-147).
Only the chosen instruction draws on its declared input. The client tail
receives the instantiated output followed by the untouched residual frame. -/
theorem instruction_client_typed {GF : BundledGFunctors} [TypeG GF]
    {imports ret returnL scope T e localCont L returnTy required}
    (client : InstructionClient imports ret returnL scope T e localCont L returnTy required)
    (certificates : InstructionCertificates (GF := GF) imports) (E : ExternalCtx)
    (available : required ⊆ E) (C : ContCtx GF) (env : Environment) (names : env.names.Perm scope)
    (matching : ContinuationsInterp returnL ret env localCont C returnTy)
    (pathsBound : ∀ a ∈ T, PathBound scope a.1) :
    ⊢ typedBody E L C (Context.interp env T) (env.close e) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.instruction_client_typed client
    certificates E available C env names matching pathsBound

/-- Lift a linked body to the instruction judgment for frozen named
[`type_rec`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/function.v#L399-422).
The source proof supplies the body at every signature instantiation. Copy
and Send apply to the exact lexical capture context. -/
theorem linked_function_instruction_typed {GF : BundledGFunctors} [TypeG GF] {imports scope n input}
    (fn : FunctionIntro n) (distinct : fn.params.toList.Nodup)
    (returnFresh : fn.ret ∉ fn.params.toList) (selfFresh : fn.self ∉ fn.ret :: fn.params.toList)
    (captures : CaptureContext (visibleScope scope fn.binders) input)
    (callee : LinkedFunctionBody imports fn scope input)
    (certificates : InstructionCertificates (GF := GF) imports)
    (E : ExternalCtx) (L : LocalCtx) (env : Environment) (names : env.names.Perm scope) :
    ⊢ typedInstruction E L (Context.interp (GF := GF) env input) (env.close fn.expr)
      ((⟨[], some (.function fn.scheme)⟩ : InstructionOutput).interp env) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.linked_function_instruction_typed
    fn distinct returnFresh selfFresh captures callee certificates E L env names

/-- The linked entry executes the original declared RHSs as ordinary CPS
expressions under the client's lexical binders. -/
def instructionMainValue {imports ret e}
    (derivation : InstructionMainDerivation imports ret e) : Value :=
  .recursive .anon [.named ret] e (instruction_client_closed (derivation static))

theorem instruction_main_typed {GF : BundledGFunctors} [TypeG GF] {imports ret e}
    (derivation : InstructionMainDerivation imports ret e)
    (certificates : ∀ κ, InstructionCertificates (GF := GF) (imports κ)) :
    TypedVal (GF := GF) (instructionMainValue derivation) mainType :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.instruction_main_typed derivation certificates

/-- Every reachable configuration of a linked instruction client is safe
and race-free from the frozen empty-heap entry. -/
theorem instruction_main_sound {GF : BundledGFunctors} [TypePreG GF] {imports ret e}
    (derivation : InstructionMainDerivation imports ret e)
    (certificates : ∀ [TypeG GF] κ, InstructionCertificates (GF := GF) (imports κ))
    {reached : Config} (reach : Reaches ([entry (instructionMainValue derivation)], Heap.empty) reached) :
    NonracingThreadpool reached.1 reached.2 ∧
      ∀ thread ∈ reached.1, PrimStep.NotStuck (thread, reached.2) :=
  typed_val_soundness
    (fun [inst : TypeG GF] => instruction_main_typed derivation (@certificates inst)) reach

/-- Adequacy at the trivial postcondition of the frozen entry. -/
theorem instruction_main_adequate {GF : BundledGFunctors} [TypePreG GF] {imports ret e}
    (derivation : InstructionMainDerivation imports ret e)
    (certificates : ∀ [TypeG GF] κ, InstructionCertificates (GF := GF) (imports κ)) :
    adequate .NotStuck (entry (instructionMainValue derivation)) Heap.empty (fun _ _ => True) :=
  ⟨fun _ _ _ _ => trivial, fun t σ thread _ reach mem =>
    (instruction_main_sound (GF := GF) derivation certificates (reached := (t, σ)) reach).2 thread mem⟩

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
