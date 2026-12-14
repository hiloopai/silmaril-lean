module

public import Silmaril.Wasm.Component.ForthVM.Linked.Thms
public import Silmaril.Wasm.Component.ForthVM.Thms

/-! # Successful packed programs never reach the dictionary word -/

public section
namespace Silmaril.Wasm.ForthVMComponent.Source.Proofs
open Component Component.Reference Execution SingleThreaded

theorem agreed (o : GrowOracle) (prof : ProfileKind) {code x v : ForthVM.Cell}
    (hs : ForthVM.spec code x = v.setWidth 64) :
    exportBehaviours prof (refHost (profile o)) () component [] "eval"
      [.int .u32 code.toNat, .int .u32 x.toNat] = {.returns (some [.int .s64 v.toNat])} ∧
    ∀ (d : Linked.Dictionary) out store, Linked.Reaches (profile o) prof d.module code x out store ↔
      out = .resolved (some [.int .s64 v.toNat]) ∧ store = d.state Nat := by
  have value : (ForthVM.spec code x).toInt = v.toNat := by
    rw [hs, ← BitVec.setWidth'_eq (by decide : 32 ≤ 64), BitVec.toInt_setWidth'_of_lt (by decide : 32 < 64)]
  have known : ForthVM.spec code x ≠ -1 := by
    intro eq
    rw [eq] at value
    change (-1 : Int) = v.toNat at value
    omega
  constructor
  · rw [eval_eq, value]
  · intro d out store
    rw [Linked.closed_iff d prof known, value]

end Silmaril.Wasm.ForthVMComponent.Source.Proofs
