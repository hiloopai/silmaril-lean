module

public import Silmaril.Wasm.Component.ForthVM.Thms
public import Silmaril.Wasm.Component.ForthVM.Linked.Thms
public import Silmaril.Wasm.Execution.ForthSource.Thms
import Silmaril.Proofs.Wasm.Component.ForthVM.Source

/-! # Compiling concrete Forth text for either Wasm component -/

public section
namespace Silmaril.Wasm.ForthVMComponent.Source
open Component Component.Reference Execution SingleThreaded

/-- The source reads a signed result. Both components return the same 32 bits
as a nonnegative integer. Any certified dictionary works, even a partial or
stateful one. An accepted source program never calls it. -/
theorem compile_correct {text : String} {p : ForthSource.Program}
    (h : ForthSource.compile text = .ok p) (o : GrowOracle) (prof : ProfileKind) (input : Int) :
    let x := BitVec.ofInt 32 input
    ∃ v : ForthVM.Cell,
      (∀ n, p.fuel ≤ n → Silmaril.Calculi.Forth.Variants.Signed.interpret 32 text n [input] = .ok [v.toInt]) ∧
      exportBehaviours prof (refHost (profile o)) () component [] "eval"
        [.int .u32 p.code.toNat, .int .u32 x.toNat] = {.returns (some [.int .s64 v.toNat])} ∧
      ∀ (d : Linked.Dictionary) out store, Linked.Reaches (profile o) prof d.module p.code x out store ↔
        out = .resolved (some [.int .s64 v.toNat]) ∧ store = d.state Nat := by
  obtain ⟨v, src, _, hs⟩ := ForthSource.compile_correct h input
  exact ⟨v, src, Proofs.agreed o prof hs⟩

end Silmaril.Wasm.ForthVMComponent.Source
