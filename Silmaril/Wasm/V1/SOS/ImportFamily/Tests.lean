module
public import Silmaril.Wasm.V1.SOS.ImportFamily.Thms
import Silmaril.Wasm.V1.SOS.ImportFamily.Audit
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamily.Tests
open Silmaril.Wasm.Execution.Runtime

example (hk : Bound 0) : (prepared hk []).store.funcs.length = 1 := allocated_length hk []
example (hk : Bound 1) : (prepared hk [⟨0, by decide⟩]).store.funcs.length = 2 := allocated_length hk _
example (hk : Bound 2) : (prepared hk [⟨1, by decide⟩, ⟨0, by decide⟩]).store.funcs.length = 3 := allocated_length hk _
example : (prepared threeBound mixed).store.funcs.length = 4 := allocated_length threeBound mixed
example : (startIndex threeBound).toNat = 3 := start_roundtrip threeBound
example (hk : Bound 2) (i : Fin 2) : (index hk i).toNat = i.val := index_roundtrip hk i
example (hk : Bound 1) :
    V1.Execution.prepare? (input 1) (sourceModule hk [⟨0, by decide⟩]) (supplied 1) = some (prepared hk [⟨0, by decide⟩]) := prepare_exact hk _
example (host : Silmaril.Wasm.Execution.Core.HostSemantics (Fin 2)) :
    Silmaril.Wasm.Execution.Core.Instantiate .spec host ((input 2).mapCode V1.Func.toLime).toCore
      (source (by decide : Bound 2) [⟨1, by decide⟩]) (coreSupplied 2) (entry (by decide : Bound 2) [⟨1, by decide⟩]) := exists_entry _ _ host

-- Actual k=3 empty success in both semantics, not just policy histories.
example : V1.Execution.Instantiation (runtimeHost emptyReply) (input 3) (sourceModule threeBound mixed) (supplied 3)
    (mixed.foldl (fun s i => nativeBump i s) (prepared threeBound mixed).store) (moduleInstance 3) (.values []) := native_count_instantiation threeBound mixed
example : Silmaril.Wasm.Execution.Core.Entry.Finishes .spec (updatingHost emptyReply) (entry threeBound mixed)
    (done (mixed.foldl (fun s i => bump i s) (store threeBound mixed)) (.values [])) (.values []) := count_finish threeBound mixed
example : (mixed.foldl (fun s i => nativeBump i s) (prepared threeBound mixed).store).globals =
    [global (⟨0, by decide⟩ : Fin 3), global (⟨2, by decide⟩ : Fin 3), global (⟨1, by decide⟩ : Fin 3), global (⟨0, by decide⟩ : Fin 3)] := native_count_globals threeBound mixed
example : (mixed.foldl (fun s i => bump i s) (store threeBound mixed)).globals =
    [(global (⟨0, by decide⟩ : Fin 3)).toCore, (global (⟨2, by decide⟩ : Fin 3)).toCore,
      (global (⟨1, by decide⟩ : Fin 3)).toCore, (global (⟨0, by decide⟩ : Fin 3)).toCore] := count_globals threeBound mixed
-- Third-token trap preserves precisely three updates; the final token0 is skipped.
example : (nativeBump (⟨1, by decide⟩ : Fin 3) (nativeBump ⟨2, by decide⟩
    (nativeBump ⟨0, by decide⟩ (prepared threeBound mixed).store))).globals =
    [global (⟨0, by decide⟩ : Fin 3), global (⟨2, by decide⟩ : Fin 3), global (⟨1, by decide⟩ : Fin 3)] := rfl
example : (bump (⟨1, by decide⟩ : Fin 3) (bump ⟨2, by decide⟩ (bump ⟨0, by decide⟩ (store threeBound mixed)))).globals =
    [(global (⟨0, by decide⟩ : Fin 3)).toCore, (global (⟨2, by decide⟩ : Fin 3)).toCore, (global (⟨1, by decide⟩ : Fin 3)).toCore] := rfl
example : ¬ CallerStart.VoidResult (.values [.int .i32 0, .int .i32 201, .int .i32 102, .int .i32 3]) := by
  change ¬ ([_ , _, _, _] : Values) = []
  simp
end Silmaril.Wasm.V1.SOS.ImportFamily.Tests
