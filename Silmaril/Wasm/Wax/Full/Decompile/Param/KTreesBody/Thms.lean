module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBody.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnOutput.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesBody

/-! # The explicit resolved body of a `KTree`

`MultiFnOutput.resolve_ktreesLowered_output` gives the resolver's output of the `KTree` family
only up to `∃ R`, and the body it picks lives in a proof module. This header makes the body
**explicit and public**, so that writer and grammar facts can be stated about one definition.

* `KTree.resolvesBodyC_bcode`: production resolution reads `c.tcode` as exactly `c.bcode`
  (#9867's `ResolvesBodyC`), in any local space with the two parameters, when every call is below
  the function count.
* `KTree.toCore_bcode`: the Core image of `c.bcode` is `c.code`, when `nf ≤ 2 ^ 32`.
* **`resolve_ktreesLowered_bcode`**: production `Resolve.module_ {}` of `ktreesLowered fs` is
  exactly `multiOutput (fs.map fun p => (p.1, kmfn p.2)) R`, for **every** `R` that agrees with
  `KTree.bcode` on the family. This is the pinned form that `multiOutput`-based writer theorems
  take.

**Premises.** Only `callsBelow` (every call target exists) and, for the Core image,
`nf ≤ 2 ^ 32`. There is no fuel premise and no typing premise.

**Method.** Structural recursion through the merged closure lemmas `ResolvesBodyC.{ofL, append,
call, const}` and `ResolvesBodyL.{localGet, binOp}`. The Core image comes from the merged
`ResolvesBodyC.ktree` and `ResolvesBodyC.unique`. The constant's bits come from the public
`Literal.intBits_intSpelling`.

**Not here:** binary-grammar facts about `KTree.bcode` (`Frag`, hints, data indices), validation
(`KTreesValid`), and the writer.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The resolver reads a constant's spelling as `kIntConst`. -/
theorem resolve_const_kIntConst (t : Silmaril.Wasm.IntType) (b : BitVec t.width) :
    Resolve.const (tconst t b) = .ok (kIntConst t b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesBodyP.const_k t b

/-- **A tree's lowered code resolves to its `bcode`**, with the two parameters in scope and every
call below `nf`. -/
theorem KTree.resolvesBodyC_bcode {t : Silmaril.Wasm.IntType} {nf n : Nat} (hn : 2 ≤ n)
    (c : KTree t) (hc : c.callsBelow nf = true) : ResolvesBodyC nf n c.tcode c.bcode :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesBodyP.tree hn c hc

/-- **The Core image of `c.bcode` is `c.code`.** -/
theorem KTree.toCore_bcode {t : Silmaril.Wasm.IntType} {nf : Nat} (hnf : nf ≤ 2 ^ 32)
    (c : KTree t) (hc : c.callsBelow nf = true) : Bridge.toCoreInstrs c.bcode = .ok c.code :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesBodyP.toCore_tree hnf c hc

/-- **Production resolution of the `KTree` family, pinned**: the output is `multiOutput` at
every `R` that agrees with `KTree.bcode` on the family. -/
theorem resolve_ktreesLowered_bcode (fs : List (String × KFn))
    (hc : ∀ p ∈ fs, p.2.2.callsBelow fs.length = true) (R : MFn → List Target.BInstr)
    (hR : ∀ p ∈ fs, R (kmfn p.2) = p.2.2.bcode) :
    Resolve.module_ {} (ktreesLowered fs) =
      .ok (multiOutput (fs.map fun p => (p.1, kmfn p.2)) R) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesBodyP.resolve_k fs hc R hR

end Silmaril.Wasm.Wax.Full.Decompile.Param
