module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.DEncode.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDLimit

@[expose] public section

/-! # The decoder's locals limit for the declared-locals profile

The byte theorems for `dMod f` (`DEncode`, `BytesSource`) assume
`f.nl ≤ Decode.maxLocals`. That premise is the production decoder's documented resource
check: it reads at most `Decode.maxLocals` declared locals per function, and
`Binary.Core.WithinLocalsLimit` states this. This file shows the premise cannot be dropped,
for this profile:

* `dMod_encoded_rejected`: for **any** successful encoder output `bs` of an over-limit `dMod f`
  (`Decode.maxLocals < f.nl`), the certified decoder returns `none`, and production
  `decompileBytes` fails with the input stage's `undecodable` class. The proof uses public
  facts only: encoder soundness (`encodeModule?_sound`), the decoder's exactness on grammar
  bytes (`decode?_of_encodes`), and `Input.ofBytes_undecodable_iff`.
* Encoder output exists separately, under the framing bound alone (`dMod_encodeModule_ok`,
  which has no locals-limit premise). So `dMod_encoded_rejected_exists` gives such bytes.
* `dOver` instantiates this at `nl = Decode.maxLocals + 1`.

**Scope.** This covers bytes the production encoder writes for this profile. It says nothing
about arbitrary input bytes, other profiles, recompilation or semantics. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- Over the limit, `dMod f` is outside the decoder's locals limit. -/
theorem dMod_not_withinLocalsLimit (f : DFn)
    (h : Silmaril.Wasm.Binary.Core.Decode.maxLocals < f.nl) :
    ¬ Silmaril.Wasm.Binary.Core.WithinLocalsLimit (dMod f) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.DLimit.not_withinLocalsLimit f h

/-- **Rejection of any encoder output over the limit.** -/
theorem dMod_encoded_rejected (f : DFn) (h : Silmaril.Wasm.Binary.Core.Decode.maxLocals < f.nl)
    {bs : List UInt8} (he : Silmaril.Wasm.Binaryen.Exe.encodeModule? (dMod f) = .ok bs) :
    Silmaril.Wasm.Binary.Core.decode? ⟨bs.toArray⟩ = none ∧
      ∃ d, Convert.decompileBytes ⟨bs.toArray⟩ = .error (.input (.undecodable d)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.DLimit.encoded_rejected f h he

/-- Such encoder output exists under the framing bound alone. -/
theorem dMod_encoded_rejected_exists (f : DFn)
    (h : Silmaril.Wasm.Binary.Core.Decode.maxLocals < f.nl) (hbound : dBound f + 14 < 2 ^ 32) :
    ∃ bs, Silmaril.Wasm.Binaryen.Exe.encodeModule? (dMod f) = .ok bs ∧
      Silmaril.Wasm.Binary.Core.decode? ⟨bs.toArray⟩ = none ∧
      ∃ d, Convert.decompileBytes ⟨bs.toArray⟩ = .error (.input (.undecodable d)) :=
  (dMod_encodeModule_ok f hbound).imp fun _ he => ⟨he, dMod_encoded_rejected f h he⟩

/-- One declared local past the limit, no writes, result `x_0`. -/
def dOver : DFn where
  t := .i32
  nl := Silmaril.Wasm.Binary.Core.Decode.maxLocals + 1
  ws := []
  r := ⟨0, by omega⟩
  bounded := by unfold Silmaril.Wasm.Binary.Core.Decode.maxLocals; decide
  readAfterWrite := Or.inl (by decide)

/-- **At `Decode.maxLocals + 1`:** the encoder writes bytes and production `decompileBytes`
rejects them as `undecodable`. -/
theorem dOver_encoded_rejected :
    ∃ bs, Silmaril.Wasm.Binaryen.Exe.encodeModule? (dMod dOver) = .ok bs ∧
      Silmaril.Wasm.Binary.Core.decode? ⟨bs.toArray⟩ = none ∧
      ∃ d, Convert.decompileBytes ⟨bs.toArray⟩ = .error (.input (.undecodable d)) :=
  dMod_encoded_rejected_exists dOver (Nat.lt_succ_self _) (by decide)

end Silmaril.Wasm.Wax.Full.Decompile.Param
