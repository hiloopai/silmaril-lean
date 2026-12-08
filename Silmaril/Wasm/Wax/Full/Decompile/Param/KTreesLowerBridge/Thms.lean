module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerBridge.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesPipeline.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabInt.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesLowerBridge

/-! # From elaboration's typed tree to lowering, and compile-back of the whole profile

This is the lowering-side bridge between body elaboration (`KTreesBodyElab`) and body lowering
(`KTreesLowerBody`).

**The typed tree is `LowTyped`** (`lowTyped_typedAt`). Take a source `i` that is `c.wax` up to
locations and hints (`KTree.Shaped`), whose kept hints are empty (`KTree.NoHints`). Take a
store satisfying elaboration's invariant `StoreInv st base (kVal t)` and holding the subtree's
cells, which are numbered from `k ≥ base`. Then elaboration's typed tree `c.typedAt i k` has the
shape production lowering turns into `c.tcode`:
* a literal's typed tree (`litTypedOf`) is exactly the decompiler literal `typedIntLit` /
  `typedI64Lit`, at both widths and for every bit pattern;
* the typing facts lowering reads come from `find_bounds`. They are the `valType?` of every
  infix left operand, rotation receiver and literal leaf.

**Elaboration at any depth** (`ktreesElabsTo_of_callsOk`). Well-typed calls suffice for
`KTreesElabsTo fs`. At every parser location assignment, `kfnElabs_all_total` gives the
typed body and the store invariant. Relocation to `c.wax` gives empty hints.

**Compile-back** (`pipeline_ktreesMod_of_callsOk`). With the function count below
`2 ^ 32`, distinct export names and well-typed calls, the production pipeline returns
`ktreesMod fs` unchanged. The earlier statements retain their depth arguments for compatibility.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- **Elaboration's typed tree is `LowTyped`.** -/
theorem lowTyped_typedAt {t : Silmaril.Wasm.IntType} (T : Typing) (base : Nat)
    (hi : StoreInv T.store base (kVal t)) {c : KTree t} {i : Instr Loc} (hs : c.Shaped i)
    (hh : c.NoHints i) (k : Nat) (hbase : base ≤ k)
    (hsize : k + c.cellCount ≤ T.store.nodes.size) :
    KTree.LowTyped T t c (c.typedAt i k) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerBridge.lowTyped_typedAt T base hi hs hh k hbase
    hsize

/-- Well-typed calls suffice for the elaboration premise of the whole profile. -/
theorem ktreesElabsTo_of_callsOk (fs : List (String × KFn)) (hcalls : callsOk fs = true) :
    KTreesElabsTo fs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerBridge.ktreesElabsTo_of_callsOk fs hcalls

/-- The production round trip preserves the module at any tree depth. -/
theorem pipeline_ktreesMod_of_callsOk (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true) :
    RoundTrip.pipeline (ktreesMod fs) = .ok (ktreesMod fs) :=
  pipeline_ktreesMod_of_elabsTo_total fs hlen hnd hcalls (ktreesElabsTo_of_callsOk fs hcalls)

/-! ## Compatibility with the bounded statements -/

theorem ktreesElabsTo_of_depth (fs : List (String × KFn)) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99999) : KTreesElabsTo fs :=
  let _ := hd
  ktreesElabsTo_of_callsOk fs hcalls

theorem pipeline_ktreesMod_of_depth (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99998) :
    RoundTrip.pipeline (ktreesMod fs) = .ok (ktreesMod fs) :=
  let _ := hd
  pipeline_ktreesMod_of_callsOk fs hlen hnd hcalls

end Silmaril.Wasm.Wax.Full.Decompile.Param
