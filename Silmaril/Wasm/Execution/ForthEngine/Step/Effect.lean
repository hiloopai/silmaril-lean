module

public import Silmaril.Wasm.Execution.ForthEngine.Step.Safety
public import Silmaril.Wasm.Execution.Core.Step

/-! # Physical allocation and commits of resident Forth plans -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Step

/-- Operand stack (Wasm order) just before the first store. -/
def prepared : List (Loc × Cell) → List Core.Val
  | [] => []
  | (q, v) :: ws => prepared ws ++ [.i32 (BitVec.ofNat 32 q.address), .i32 v]

/-- Byte writes in commit order, keeping the memory type and its limits. -/
def writeMem (mi : Core.MemInst) : List (Loc × Cell) → Option Core.MemInst
  | [] => some mi
  | (q, v) :: ws => do
    let bytes ← Execution.Memory.store mi.bytes q.address (count := 4) v
    writeMem { mi with bytes } ws

def Reserve (P : Numerics.Profile) (ma : Nat) (mi : Core.MemInst) :
    Option Cell → Option Core.MemInst → Prop
  | none, out => out = some mi
  | some i, out => Room.Grant P ma mi i out

/-- Ordinary plans either leave the memory unchanged or commit every write.
Only a commit can request allocation. The provider is handled separately. -/
inductive Effect (P : Numerics.Profile) (ma : Nat) (mi : Core.MemInst) (im : Image) :
    Plan → Core.MemInst → Image → Status → Prop where
  | done (status : Status) : Effect P ma mi im (.done status) mi im status
  | fail {need ws} (refused : Reserve P ma mi need none) :
      Effect P ma mi im (.commit need ws) mi im .allocation
  | commit {need ws next out} (granted : Reserve P ma mi need (some next))
      (written : writeMem next ws = some out) :
      Effect P ma mi im (.commit need ws) out (applyWrites im ws) .ok

/-- The ordinary branch can only replace the engine's private memory.
The external branch retains the exact final store, scratch frame and Core
result of the adapter, including any provider effects preceding a trap. -/
inductive Denotes {H : Type} (P : Numerics.Profile) (host : Core.HostSemantics H)
    (s : Core.Store H) (f : Core.Frame) (ma : Nat) (mi : Core.MemInst) (im : Image)
    (ext : Expr) : Plan → Core.Store H → Core.Frame → Core.Result → Prop where
  | ordinary {p out im' status} (h : Effect P ma mi im p out im' status) :
      Denotes P host s f ma mi im ext p (s.setMem ma out) f (.values [.i32 status.code])
  | external {id t g r}
      (h : Core.Steps P host ⟨s, f, Core.expression ext⟩ ⟨t, g, r.toAdmin⟩) :
      Denotes P host s f ma mi im ext (.external id) t g r

end Silmaril.Wasm.Execution.ForthEngine.Step
