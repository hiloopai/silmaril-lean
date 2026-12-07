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

**The profile's elaboration premise** (`ktreesElabsTo_of_depth`). `KTreesElabsTo fs` holds when
calls are well-typed (`callsOk`) and every tree satisfies `elabDepth ≤ 99999`. At each location
assignment, `kfnElabs_all` gives the typed body and its store. The parser's located body has
empty hints, because relocation to `Loc.dummy` gives `c.wax`.

**Compile-back of the profile** (`pipeline_ktreesMod_of_depth`). Production
`RoundTrip.pipeline (ktreesMod fs) = .ok (ktreesMod fs)` holds given:
* the index bound;
* distinct export names;
* `callsOk fs`;
* every tree satisfies `elabDepth ≤ 99998`.

The single depth bound covers both dispatchers. Elaboration needs `elabDepth ≤ 99999`, and
lowering needs `depth + 2 ≤ Lower.dispatchFuel`, which follows because `depth ≤ elabDepth`. The
bound is sufficient, not exact. Production fuel does bound the depth (#8720).

**Not covered.** Wasm validation, binary encoding and text output. No production code is
changed.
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

/-- **`KTreesElabsTo` for the whole profile**, from `callsOk` and the elaboration bound. -/
theorem ktreesElabsTo_of_depth (fs : List (String × KFn)) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99999) : KTreesElabsTo fs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerBridge.ktreesElabsTo_of_depth fs hcalls hd

/-- **Compile-back of the profile**, from bounds alone. -/
theorem pipeline_ktreesMod_of_depth (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99998) :
    RoundTrip.pipeline (ktreesMod fs) = .ok (ktreesMod fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerBridge.pipeline_ktreesMod_of_depth fs hlen hnd
    hcalls hd

end Silmaril.Wasm.Wax.Full.Decompile.Param
