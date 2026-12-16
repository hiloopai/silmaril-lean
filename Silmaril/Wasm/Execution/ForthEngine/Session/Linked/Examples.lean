module

public import Silmaril.Wasm.Execution.ForthEngine.Session.Linked.Thms
public import Silmaril.Wasm.Execution.ForthEngine.Session.Linked.Counter
public import Silmaril.Wasm.Binary.Core.Decode
public import Silmaril.Data.IncludeBytes.Types
import Silmaril.Data.IncludeBytes
import Silmaril.Wasm.Verify.Kernel.Defs
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Session.Linked.Counter

/-! # A stateful linked interpreter that is reusable after a provider trap -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Session.Linked.Counter

open Core Numerics SingleThreaded SingleThreaded.Det
open ForthVM (Cell)
variable {P : Profile} {host : HostSemantics Nat}

/-- Re-elaborate this file when the binary changes. -/
theorem decode_eq :
    Binary.Core.decode? (include_bytes "../../../../../../examples/wasm-demos/forth-linked/counter.wasm")
      = some module := by kernel_rfl

theorem loaded (o : GrowOracle) :
    Loaded (profile o) noHost ⟨{}, module, []⟩ ⟨provider 0, dictionary⟩ ∧
    Loaded (profile o) noHost ⟨provider 0, ForthLinked.module, [.func 0]⟩
      ⟨store 0, ForthLinked.modInst 0 1⟩ :=
  Proofs.loaded o

/-- The actual word increments the counter modulo 2³², even when it traps. -/
theorem word_steps (n x : Cell) :
    Steps P host (invoke (store n) 0 [.i32 x]) ⟨store (n + 1), {}, (answer n x).toAdmin⟩ :=
  Proofs.word_steps n x

theorem reusable (o : GrowOracle) : Reusable o 0 (fun s => ∃ n, s = store n) :=
  Proofs.reusable o

theorem installed (n : Cell) : ForthLinked.Installed (store n) 0 1 :=
  ⟨⟨_, rfl⟩, rfl, rfl⟩

/-- No hypotheses about the provider or the programs. -/
theorem all_sessions (o : GrowOracle) (n : Cell) (qs : List Input) (t : Store Nat) (rs : List Reply) :
    Run (eval (profile o) noHost 0) (store n) qs t rs ↔
      Run (Call (profile o) noHost (ForthLinked.modInst 0 1)) (store n) (qs.map encode) t rs :=
  sessions_iff (reusable o) (installed n) ⟨n, rfl⟩

theorem source_trace (o : GrowOracle) :
    Run (eval (profile o) noHost 0) (store 0) queries (store 3) replies :=
  Proofs.source_trace o

theorem trap_then_resume (o : GrowOracle) (t : Store Nat) (rs : List Reply) :
    Run (Call (profile o) noHost (ForthLinked.modInst 0 1)) (store 0) (queries.map encode) t rs ↔
      t = store 3 ∧ rs = replies :=
  witnessed_iff (installed 0) (source_trace o) t rs

end Silmaril.Wasm.Execution.ForthEngine.Session.Linked.Counter
