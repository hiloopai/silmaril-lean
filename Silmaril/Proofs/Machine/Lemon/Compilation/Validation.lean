module

public import Silmaril.Machine.Lemon.Compilation.Validation.Defs
public import Silmaril.Machine.Lemon.Grammar.Thms
import Silmaril.Machine.CBackend.Lir.Bag.Translation.Thms

@[expose] public section
namespace Silmaril.Machine.Lemon.Compilation.Proofs

open Silmaril.Machine.Link.Contract (Image Extends)
open Native

private theorem stepIn {b : Bounds} {s t} (step : b.Step s t) {image : Image}
    (included : Extends b.code image) : ({ b with code := image } : Bounds).Step s t := by
  obtain ⟨⟨byte, flags, hx, hw, held⟩, rest⟩ := step
  exact ⟨⟨byte, flags, hx, hw, included _ _ _ held⟩, rest⟩

private theorem runIn {watch : Silmaril.X86.Word → Option (Hook × Transfer)} {b exit s calls final}
    (run : Native.Run watch b exit s calls final) :
    ∀ image, Extends b.code image → Native.Run watch { b with code := image } exit s calls final := by
  induction run with
  | ret inside step ret exit =>
    exact fun _ included => .ret inside (stepIn step included) ret exit
  | next inside step stays ordinary _ ih =>
    exact fun image included => .next inside (stepIn step included) stays ordinary (ih image included)
  | call inside step callee watched transfer caller callStack abi _ returnABI _ body rest =>
    exact fun image included => .call inside (stepIn step included) callee watched transfer caller callStack
      abi (body image included) returnABI (rest image included)

theorem nativeRun {bag : AssemblyBag} {watch b exit s calls final}
    (run : bag.Run watch b exit s calls final)
    (provider : ∀ address hook transfer, watch address = some (hook, transfer) →
      Extends (bag.providers address) b.code) :
    Native.Run watch b exit s calls final := by
  induction run with
  | ret _ inside step ret atExit => exact .ret inside step ret atExit
  | next _ inside step stays ordinary _ ih => exact .next inside step stays ordinary ih
  | call _ inside step callee watched transfer caller callStack abi body returnABI _ ih =>
    exact .call inside step callee watched transfer caller callStack abi
      (runIn body _ (provider _ _ _ watched)) returnABI ih

variable {C A K S R T V W O D L : Type}
variable {spec : Spec C A K S R T V W O D} {native : AssemblyBag}

theorem method (h : native.Contract spec) {req state frame s exit address}
    (entry : native.Admitted spec req state frame s exit address) :
    Total (spec.bounds req state frame s) (spec.watch req) exit s (spec.outcomeAt frame req state s) := by
  obtain ⟨⟨calls, final, run⟩, all⟩ := h.2 req state frame s exit address entry
  have erased := nativeRun run (fun a h₁ t seen => by
    change Extends (native.providers a) frame.image
    rw [entry.image]
    exact (h.1.providers req a h₁ t seen).1)
  exact ⟨⟨calls, final, erased⟩, all⟩

theorem validCompilation (h : native.Contract spec) : ValidCompilation spec native.image := by
  refine ⟨h.1.wellFormed, h.1.image, ?_, h.1.growth, ?_⟩
  · intro m a entry
    obtain ⟨byte, flags, hx, hw, held⟩ := (h.1.entries m a entry).1
    exact ⟨byte, flags, hx, hw, h.1.code _ _ _ held⟩
  · intro req state frame s exit address linked entry pcEntry watchEntry watchExit abi ready rep reqReady
    exact method h ⟨linked, entry, pcEntry, watchEntry, watchExit, abi, ready, rep, reqReady⟩

theorem validated [DecidableEq L] {bag inst rep}
    (correct : IR.BagContract spec.grammar rep bag inst)
    (witness : Validation spec native (L := L) bag inst rep) : native.Contract spec := by
  refine ⟨witness.installed, ?_⟩
  intro req state frame s exit address admitted
  obtain ⟨mem, entry⟩ := witness.entry req state frame s exit address admitted
  have exported := witness.exports req.method
  rw [admitted.entry] at exported
  cases hentry : bag.entry req.method with
  | none => simp [hentry] at exported
  | some f =>
    have canonical := correct.2.2 req state frame.resources mem f hentry
      (witness.obs.inputRep state s mem entry admitted.represented)
      (witness.obs.inputReady req state s mem entry admitted.ready)
    let b := spec.bounds req state frame s
    let resultRel := fun calls values out (ret : Calls × Silmaril.X86.Sse9.XState) =>
      returned s exit ret.2 ∧
        List.Forall₂ (fun a b => witness.provider req a.target = some (pc b.entry) ∧
          Grammar.CallModel.Refines (IR.callModel rep.storage) callModel a b) calls ret.1 ∧
        witness.obs.output ret.2 values out ∧ witness.obs.effects s ret.2 mem out
    have transfer := canonical.transfer
      (scopedRun := fun ret : Calls × Silmaril.X86.Sse9.XState =>
        native.Run (spec.watch req) b exit s ret.1 ret.2)
      (ambient := fun ret => Native.Run (spec.watch req) b exit s ret.1 ret.2)
      (resultRel := resultRel)
      (targetPost := fun ret => returned s exit ret.2 ∧ spec.outcomeAt frame req state s ret.1 ret.2)
      (fun start starts => by
        constructor
        · intro calls values out runs
          obtain ⟨actual, final, run⟩ :=
            witness.progress req state frame s exit address f mem start calls values out
              admitted hentry entry starts runs
          exact ⟨(actual, final), run⟩
        · rintro ⟨actual, final⟩ run
          obtain ⟨abi, calls, values, out, runs, related, output, effects⟩ :=
            witness.returns req state frame s exit address f mem start actual final
              admitted hentry entry starts run
          exact ⟨calls, values, out, runs, abi, related, output, effects⟩)
      (fun calls values out ret ⟨abi, related, output, effects⟩
          ⟨result, events, after, outcome, value, represented, observed, _⟩ =>
        ⟨abi, result, events, after, Grammar.Outcome.transport (fun h => h.2) outcome related,
          witness.obs.result ret.2 values out result output value,
          witness.obs.outputRep after ret.2 values out output represented,
          witness.obs.events req s ret.2 mem out events effects observed⟩)
    obtain ⟨⟨⟨calls, final⟩, runs⟩, all⟩ := transfer
    exact ⟨⟨calls, final, runs⟩, fun calls final run => all (calls, final) run⟩

end Silmaril.Machine.Lemon.Compilation.Proofs
