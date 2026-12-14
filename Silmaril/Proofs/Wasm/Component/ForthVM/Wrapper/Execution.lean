module

public import Silmaril.Wasm.Component.ForthVM.Wrapper.Defs
public import Silmaril.Wasm.Component.Reference.Adequacy.Thms
public import Silmaril.Wasm.Component.Reference.Sound.Thms
public import Silmaril.Wasm.Component.Reference.SessionAdequacy.Readback.Thms
public import Silmaril.Wasm.Game.Machine.Thms
public import Silmaril.Wasm.Game.Machine.Result.Thms
public import Silmaril.Wasm.Game.Termination.Thms

/-! # Transferring a Core evaluation through instantiation and canonical lift -/

public section
namespace Silmaril.Wasm.ForthVMComponent.Wrapper.Proofs
open Component Component.Reference Game Execution.Core SingleThreaded
open Numerics (Profile)

variable {m : Wasm.Module} {I : ScalarInstance}

theorem adequate (hi : (simple m).mod.IsInst I) (hn : funcExportNames m = ["eval"]) :
    (simple m).Adequate where
  good := ⟨by simp [simple], by
    intro x hx
    have : x = evalExport := List.mem_singleton.mp hx
    subst x
    exact ⟨"eval", rfl⟩⟩
  floatFree := by
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact ⟨rfl, rfl⟩
  inst := ⟨⟨I, hi⟩, hn⟩
  arity := by
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact ⟨by decide, by decide, by decide⟩

variable {o : GrowOracle} {c d : Config Nat} {r : Execution.Core.Result}

/-- Even a deterministic Core profile allows administrative steps in
different orders. A path to a result rules out other results and infinity. -/
theorem normal (steps : Steps (profile o) Det.noHost c d) (result : d.code = r.toAdmin) :
    (∀ e t, Steps (profile o) Det.noHost c e → e.code = t.toAdmin → t = r) ∧
      ¬ Diverges (profile o) Det.noHost c := by
  let start := Thread.active c.frame c.code
  obtain ⟨s, th, path, terminal⟩ :=
    (ret_iff_core (t := start) (s := c.store)).mpr ⟨d, steps, result⟩
  have done := resultAt_no_internal (P := profile o) terminal
  constructor
  · intro e t he ht
    obtain ⟨s', th', path', terminal'⟩ :=
      (ret_iff_core (t := start) (s := c.store)).mpr ⟨e, he, ht⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (reach_normal_unique path' path (resultAt_no_internal terminal') done)
    exact ResultAt.unique terminal' terminal
  · rintro ⟨trace, zero, next⟩
    apply reach_normal_not_infinite path done
    exact ⟨fun i => ((trace i).store, .active (trace i).frame (trace i).code),
      by simp [zero, start], fun i => ⟨_, _, rfl, next i⟩⟩

variable {code input : BitVec 32} {v : BitVec 64}

theorem lower : checkLower evalExport.ty.params (args code input) =
    some [Flat.i32 code, Flat.i32 input] := rfl

theorem lift : liftOutcome evalExport.ty (some [Flat.i64 v]) = returned v := rfl

theorem mayCall {P : Profile} (prof : ProfileKind) (hi : (simple m).mod.IsInst I)
    (hn : funcExportNames m = ["eval"])
    (steps : Steps P Det.noHost (invoke I.store (I.addrs.getD 0 0) [.i32 code, .i32 input]) d)
    (ret : d.code = vals [.i64 v]) :
    returned v ∈ exportBehaviours prof (refHost P) () (simple m).toRef [] "eval"
      ((args code input).map toRefVal) := by
  have hs : returned v ∈ exportSpec P (simple m) evalExport (args code input) := by
    rw [exportSpec, lower]
    left
    exact ⟨_, ⟨I, hi, d, .values [.i64 v], steps, ret, rfl⟩, lift.symm⟩
  exact Simple.specToRef _ prof (simple m) (adequate hi hn) ⟨0, by simp [simple]⟩ _ rfl hs trivial

theorem exactCall (prof : ProfileKind) (hi : (simple m).mod.IsInst I)
    (hn : funcExportNames m = ["eval"])
    (steps : Steps (profile o) Det.noHost
      (invoke I.store (I.addrs.getD 0 0) [.i32 code, .i32 input]) d)
    (ret : d.code = vals [.i64 v]) :
    exportBehaviours prof (refHost (profile o)) () (simple m).toRef [] "eval"
      ((args code input).map toRefVal) = {returned v} := by
  have hc := adequate hi hn
  have typed : ValTy.checkList evalExport.ty.params (args code input) = true := rfl
  obtain ⟨unique, noInfinite⟩ := normal (r := .values [.i64 v]) steps ret
  apply Set.Subset.antisymm
  · intro b hb
    have hs := refToSpec_of_arity (profile o) prof (simple m) hc.good hc.floatFree hc.inst hc.arity
      evalExport (by simp [simple]) _ typed hb
    rw [exportSpec, lower] at hs
    rcases hs with ⟨_, ⟨J, hj, e, t, he, ht, rfl⟩, rfl⟩ | ⟨_, J, hj, hd⟩
    · cases NumModule.inst_unique hi hj
      rw [unique e t he ht]
      exact lift
    · cases NumModule.inst_unique hi hj
      exact (noInfinite hd).elim
  · exact Set.singleton_subset_iff.mpr (mayCall prof hi hn steps ret)

end Silmaril.Wasm.ForthVMComponent.Wrapper.Proofs
