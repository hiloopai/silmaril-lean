module

public import Silmaril.SSA.MLIR.SQLite.ImportLLVM.Defs
public import Silmaril.SSA.MLIR.SQLite.Thms

public section
namespace Silmaril.MLIR.SQLite.ImportLLVM.Proofs

open Silmaril.SSA.SQLite

theorem translate_tree (calls : CallsABI.Env) (b : LLVMLifting.Body)
    (ok : b.Permitted calls) (a : b.sig.Args) (k : Nat) :
    run (translate calls b ok).cfg (k + 3) (input b.sig.params a) =
      (b.lower calls ok a).bind (fun v => .done (some (pack b.sig.result v))) := by
  cases b with
  | constant _ _ => rfl
  | roundup => rfl
  | read _ _ => rfl
  | readOrZero f => exact field_run .i32 f.offset 0 a.1 k
  | clear o => cases o <;> rfl
  | copySize => rfl
  | discard c => rfl

open Silmaril.SSA.SimpleProfiles

theorem observe_pack {calls W E} (r : Option CallsABI.Ty) (kind : LLVMLifting.Kind)
    (g : Grants) (h : Heap) (m : CallsABI.Model W E)
    (tree : Tree (kind.dialect calls) (CallsABI.Result r)) :
    kind.observe g h m (tree.bind fun v => .done (some (pack r v))) =
      encode r kind (kind.observe g h m tree) := by
  cases kind with
  | pure =>
    erw [scalar_done tree]
    rfl
  | mem =>
    change (tree.bind fun v => .done (some (pack r v))).runMem g h = _
    erw [runMem_bind]
    change _ = (tree.runMem g h).map (fun pair => (some (pack r pair.1), pair.2))
    cases tree.runMem g h <;> rfl
  | helper => exact runCalls_bind m tree (fun v => .done (some (pack r v)))

end Silmaril.MLIR.SQLite.ImportLLVM.Proofs
