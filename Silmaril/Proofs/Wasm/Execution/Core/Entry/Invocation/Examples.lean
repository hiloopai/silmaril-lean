module

import Silmaril.Wasm.Execution.Core.Entry.Invocation.Thms
import Silmaril.Wasm.Execution.Core.Inversion.Thms

/-! # Two outcomes of the very same call, and an explicit return -/

namespace Silmaril.Proofs.Wasm.Execution.Core.Entry.Invocation.Examples

open Silmaril.Wasm Silmaril.Wasm.Execution.Core Silmaril.Wasm.Execution.Core.Entry.Invocation
  Silmaril.Wasm.Validation Silmaril.Wasm.Numerics

private def ty : RecType := ⟨[⟨true, [], .func ⟨[], [.i32]⟩⟩]⟩
private def d : DefType := (Context.rollGroup {} ty)[0]'(by decide +kernel)
private theorem expand : Expand d (.func .nil (.cons .i32 .nil)) := Expand.iff.mpr rfl

private def caller : Frame := { module := { funcs := [0] }, locals := [some (.i32 17)] }
private def provider : FuncInst Unit := ⟨d, {}, .host ()⟩
private def start : Store Unit := { funcs := [provider] }
private def changed : Store Unit := { start with funcs := [provider, provider] }
private def host : HostSemantics Unit := fun _ _ _ o =>
  o = .returned start (.values [.i32 7]) ∨ o = .returned changed .trap

private theorem answer (P : Profile) {s : Store Unit} {r : Result}
    (h : host () start [] (.returned s r)) :
    Entry.Finishes P host (invoke start 0 []) ⟨s, {}, r.toAdmin⟩ r :=
  ⟨.single (.callRefHost (fi := provider) trivial rfl expand rfl rfl h), rfl⟩

private def site : Config Unit :=
  ⟨start, caller, vals [.i32 42] ++ [.plain (.call ⟨0⟩), constI32 9]⟩

example (P : Profile) : Steps P host site ⟨start, caller, vals [.i32 42, .i32 7, .i32 9]⟩ :=
  call_seq (ws := [.i32 42]) (rest := [constI32 9]) (f := caller) (x := ⟨0⟩)
    (fi := provider) rfl rfl expand rfl (answer P (.inl rfl))

example (P : Profile) : Steps P host site ⟨changed, caller, [.trap]⟩ := by
  have h := call_seq (ws := [.i32 42]) (rest := [constI32 9]) (f := caller) (x := ⟨0⟩)
    (fi := provider) rfl rfl expand rfl (answer P (.inr rfl))
  exact h.tail (.trapInstrs (vs := [.i32 42]) (.inl (by decide)))

private def fn : Func := ⟨⟨0⟩, [], [.intConst .i32 5, .return_, .unreachable]⟩
private def wasm : FuncInst Unit := ⟨d, {}, .wasm fn⟩
private def installed : Store Unit := { funcs := [wasm] }

example (P : Profile) : Entry.Finishes P host (invoke installed 0 [])
    ⟨installed, {}, vals [.i32 5]⟩ (.values [.i32 5]) := by
  apply (invoke_body_iff (fi := wasm) (fn := fn) rfl rfl expand rfl).mpr
  exact ⟨_, _, _, .refl, .ret (vs := [.i32 5]) (rest := [.plain .unreachable]),
    .ret (vs' := []) (vs := [.i32 5]) (rest := []) rfl, .refl, rfl⟩

end Silmaril.Proofs.Wasm.Execution.Core.Entry.Invocation.Examples
