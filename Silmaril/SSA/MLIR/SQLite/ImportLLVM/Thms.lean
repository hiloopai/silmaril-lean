module

public import Silmaril.SSA.MLIR.SQLite.ImportLLVM.Defs
public import Silmaril.SSA.MLIR.SQLite.Thms
public import Silmaril.SSA.SQLite.LLVMLifting.Examples.Thms
import Silmaril.Proofs.SSA.MLIR.SQLite.ImportLLVM.Translate

/-! Relations among ordered MLIR, the checked LLVM templates and
Neel Krishnaswami's intrinsic SSA. -/

public section
namespace Silmaril.MLIR.SQLite.ImportLLVM

open Silmaril.SSA.SQLite
open Silmaril.SSA.SimpleProfiles (Span Grants Heap)

/-- Equality with the *erased* tree, independent of its interpreter. -/
theorem translate_tree (calls : CallsABI.Env) (b : LLVMLifting.Body)
    (ok : b.Permitted calls) (a : b.sig.Args) (k : Nat) :
    run (translate calls b ok).cfg (k + 3) (input b.sig.params a) =
      (b.lower calls ok a).bind (fun v => .done (some (pack b.sig.result v))) :=
  Proofs.translate_tree calls b ok a k

/-- On the defined-input domain, running MLIR gives the LLVM evaluation
with a CF return slot. In particular, memory rejection and all finite
helper effects are preserved. -/
theorem translate_correct {W E} (calls : CallsABI.Env) (b : LLVMLifting.Body)
    (ok : b.Permitted calls) (a : b.sig.Args) (src dst : Span) (safe : b.Safe src dst a)
    (g : Grants) (h : Heap) (m : CallsABI.Model W E) (k : Nat) :
    b.kind.observe g h m (run (translate calls b ok).cfg (k + 3) (input b.sig.params a)) =
      encode b.sig.result b.kind (b.eval src dst g h m a) := by
  rw [translate_tree, b.lower_correct calls ok a src dst safe]
  exact Proofs.observe_pack b.sig.result b.kind g h m (b.lower calls ok a)

/-- Consume the existing certificate of exact LLVM spelling, per-function
admission and invocation-specific erasure safety. -/
theorem checked {W E} {f : LLVMLifting.Fixture} {text calls src dst a}
    (r : LLVMLifting.Rewrite f text calls src dst a) (g : Grants) (h : Heap)
    (m : CallsABI.Model W E) (k : Nat) :
    f.body.kind.observe g h m
        (run (translate calls f.body r.permitted).cfg (k + 3) (input f.body.sig.params a)) =
      encode f.body.sig.result f.body.kind (f.body.eval src dst g h m a) :=
  translate_correct calls f.body r.permitted a src dst r.safe g h m k

/-- When compiled to an intrinsic SSA body, both targets give the same
requests in the same order for every possible sequence of replies. -/
theorem translate_program {calls b} (p : LLVMLifting.Program b calls) (a : b.sig.Args) (k : Nat) :
    run (translate calls b p.permit).cfg (k + 3) (input b.sig.params a) =
      (p.target.tree a).bind (fun v => .done (some (pack b.sig.result v))) := by
  rw [p.agrees]
  exact translate_tree calls b p.permit a k

open LLVMLifting.Examples in
/-- All catalog entries translate under the caller-specific allowlists.
This count concerns the available templates, not all LLVM definitions. -/
theorem catalog_coverage :
    catalog.length = 19 ∧ catalog.all (fun f => decide (f.body.Permitted (permittedCalls f.name))) = true :=
  by decide +kernel

/-- Erasing nsw on a signed overflow would manufacture a defined return. -/
theorem roundup_needs_guard :
    LLVMLifting.roundup? 0x7fffffff = none ∧
      (run roundup 1 (.cons 0x7fffffff#32 .nil)).value = some (.cons 0x80000000#32 .nil) :=
  ⟨by decide +kernel, rfl⟩

end Silmaril.MLIR.SQLite.ImportLLVM
