module

import Silmaril.Data.KBytesLiteral.Producer
public import Silmaril.Prelude.Bytes.Literal.Window.Elab
public import Silmaril.Prelude.SliceCert.Elab
import Silmaril.Prelude.Bytes.Literal.Window.Thms
meta import Lean.Elab.GuardMsgs

namespace Silmaril.Data.KBytesLiteral.Examples

open KBytes

example : sample.block? 3 = some sample_3 := by
  fail_if_success rfl
  exact byte_cert% sample block 3

example : (sample.block? 4).map KBytes.len = some 2 := by
  rw [byte_cert% sample block 4]
  rfl

example : sample.window? 4 8 = some (.leaf 4 0x08070605) :=
  byte_cert% sample window 4 to 8

example : sample.window? 4 8 = some sample_4_to_8 := by
  fail_if_success rfl
  exact lookup_cert% (Silmaril.KBytes.Literal.checked @ 1 segment sample.window? 4 8)

/-- error: no lookup certificate for Silmaril.KBytes.Literal.checked@2 segment sample.window? 4 8 -/
#guard_msgs (whitespace := lax) in
example : sample.window? 4 8 = some sample_4_to_8 :=
  lookup_cert% (Silmaril.KBytes.Literal.checked @ 2 segment sample.window? 4 8)

example : windowFromBlock sample 1 3 4 = some sample_7_to_11 := by
  fail_if_success rfl
  exact lookup_chain% [Silmaril.KBytes.Literal.checked @ 1 composition windowFromBlock sample 1 3 4,
    Silmaril.KBytes.Literal.checked @ 1 segment sample.window? 0x7 0xB]

/-- error: no lookup certificate for Silmaril.KBytes.Literal.checked@1 composition sample.window? 7 11 -/
#guard_msgs (whitespace := lax) in
example : windowFromBlock sample 1 3 4 = some sample_7_to_11 :=
  lookup_chain% [Silmaril.KBytes.Literal.checked @ 1 composition windowFromBlock sample 1 3 4,
    Silmaril.KBytes.Literal.checked @ 1 composition sample.window? 7 11]

/-- error: lookup composition length 1 exceeds the limit 0 -/
#guard_msgs in
open Lean Elab Command in
run_cmd do
  let key : SliceCert.LookupKey := ⟨``sample, Literal.certProfile,
    ⟨``Literal.window?, #[mkNatLit 7, mkNatLit 11]⟩, .segment⟩
  let _ ← liftTermElabM <| SliceCert.composeLookup #[key] 0
  pure ()

open Lean Elab Command in
run_cmd do
  let key : SliceCert.NamedKey := ⟨``sample, ⟨``Literal.window?, #[mkNatLit 7, mkNatLit 11]⟩,
    Literal.byteAddressSpace⟩
  let record ← liftCoreM <| SliceCert.lookupNamed key
  unless record.valueDecl == ``sample_7_to_11 && record.equation == ``sample_7_to_11_eq &&
      record.bounds.start == 7 && record.bounds.stop == 11 &&
      record.bounds.theoremName == ``sample_7_to_11_bounds do
    throwError "cross-block named record did not survive import"

example : SliceCert.BoundsHold 7 11 sample.logicalLen := sample_7_to_11_bounds
example : SliceCert.BoundsHold 16 18 sample.logicalLen := sample_4_bounds

example : 7 + (11 - 7) ≤ sample.bytes.len :=
  sample.len_eq.symm ▸ (by decide : 7 + (11 - 7) ≤ 18)

example : (sample.window? 7 11).bind (fun bytes => bytes.readLE 1 2) = some 0x0a09 := by
  fail_if_success rw [byte_cert% sample window 4 to 8]
  rw [byte_cert% sample window 7 to 11]
  change sample_7_to_11.readLE 1 2 = _
  have fits : 1 + 2 ≤ sample_7_to_11.len := by decide
  rw [KBytes.readLE, ite_eq_left fits]
  rfl

example : (sample.window? 18 18).map KBytes.len = some 0 := by
  rw [byte_cert% sample window 18 to 18]
  rfl

example : sample_7_to_11.wf = true :=
  (Literal.window?_spec (byte_cert% sample window 7 to 11)).2.2.1

example : sample_7_to_11 = .node 4 (.leaf 1 0x08) (.leaf 3 0x0b0a09) := rfl

-- The same cross-boundary bytes can be held by a node or a single packed leaf.
private def split : Literal := ⟨.node 4 (.leaf 2 0x0201) (.leaf 2 0x0403), 2, by decide, rfl⟩
private def packed : KBytes := .leaf 4 0x04030201

example : KBytes.node 2 (.leaf 1 2) (.leaf 1 3) ≈ packed.slice 1 2 :=
  Literal.window?_equiv_slice (source := split) (start := 1) (stop := 3) rfl rfl rfl

example : KBytes.node 2 (.leaf 1 2) (.leaf 1 3) ≠ packed.slice 1 2 :=
  fun h => KBytes.noConfusion h

-- Invalid queries on a checked source and rejection of malformed input.
private def small : Literal := ⟨.leaf 2 0x0201, 1, by decide, rfl⟩

example : small.window? 2 1 = none := rfl
example : small.window? 1 3 = none := rfl
example : small.window? 3 3 = none := rfl
example : small.block? 2 = none := rfl
example : (Literal.ofKBytes? (.node 5 (.leaf 1 1) (.leaf 1 2)) 1).isNone = true := rfl
example : (Literal.ofKBytes? (.leaf 1 1) 0).isNone = true := rfl

/-- error: no lookup certificate for Silmaril.KBytes.Literal.checked@1 segment sample.window? 1 3 -/
#guard_msgs (whitespace := lax) in
example : sample.window? 1 3 = some sample_4_to_8 := byte_cert% sample window 1 to 3

namespace Other

kbytes_def sampleBytes of_chunks 2 3 [0x2211, 0x33]
kbytes_literal sample of_kbytes sampleBytes blocks [1] windows []

example : sample.block? 1 = some (.leaf 1 0x33) := byte_cert% sample block 1

kbytes_def wideBytes of_chunks 64 65 [0xab283741, 0x3e]
kbytes_literal wide of_kbytes wideBytes blocks [0] windows []

example : (wide.block? 0).map KBytes.len = some 64 := by
  rw [byte_cert% wide block 0]
  rfl

/-- error: slice certificate `Silmaril.Data.KBytesLiteral.Examples.Other.sample_1_eq` must prove sample.block? 0 = some sample_1 -/
#guard_msgs (whitespace := lax) in
run_cmd do
  let rhs := Lean.mkApp2 (Lean.mkConst ``Option.some [0]) (Lean.mkConst ``KBytes) (Lean.mkConst ``sample_1)
  Lean.Elab.Command.liftCoreM <| SliceCert.registerLookup
    ⟨``sample, Literal.certProfile, ⟨``Literal.block?, #[Lean.mkNatLit 0]⟩, .segment⟩ rhs ``sample_1_eq

/-- error: duplicate lookup certificate for Silmaril.KBytes.Literal.checked@1 segment sample.block? 1 -/
#guard_msgs (whitespace := lax) in
run_cmd do
  let rhs := Lean.mkApp2 (Lean.mkConst ``Option.some [0]) (Lean.mkConst ``KBytes) (Lean.mkConst ``sample_1)
  Lean.Elab.Command.liftCoreM <| SliceCert.registerLookup
    ⟨``sample, Literal.certProfile, ⟨``Literal.block?, #[Lean.mkNatLit 1]⟩, .segment⟩ rhs ``sample_1_eq

/-- error: slice certificate `Silmaril.Data.KBytesLiteral.Examples.Other.sample_1_eq` must prove sample.block? 1 = none -/
#guard_msgs (whitespace := lax) in
register_lookup sample_1_eq for
  (Silmaril.KBytes.Literal.checked @ 2 segment sample.block? 1) as none

/-- error: bounds theorem `Silmaril.Data.KBytesLiteral.Examples.Other.sample_1_bounds` must prove SliceCert.BoundsHold 1 3 sample.logicalLen -/
#guard_msgs (whitespace := lax) in
open Lean Elab Command in
run_cmd do
  let rhs := mkApp2 (mkConst ``Option.some [0]) (mkConst ``KBytes) (mkConst ``sample_1)
  liftCoreM <| SliceCert.registerNamed ⟨``sample, ⟨``Literal.block?, #[mkNatLit 1]⟩,
    Literal.byteAddressSpace⟩ ⟨``sample_1, rhs, ``sample_1_eq, ⟨1, 3, ``Literal.logicalLen, ``sample_1_bounds⟩⟩

/-- error: kbytes_literal: selection `Silmaril.Data.KBytesLiteral.Examples.Other.bad_2_to_4` is outside the logical bounds -/
#guard_msgs in
kbytes_literal bad of_kbytes sampleBytes blocks [] windows [(2, 4)]

/-- error: kbytes_literal: declaration name collision `Silmaril.Data.KBytesLiteral.Examples.Other.duplicate_0` -/
#guard_msgs in
kbytes_literal duplicate of_kbytes sampleBytes blocks [0, 0] windows []

private def occupied_0 : Nat := 0

/-- error: kbytes_literal: declaration name collision `Silmaril.Data.KBytesLiteral.Examples.Other.occupied_0` -/
#guard_msgs in
kbytes_literal occupied of_kbytes sampleBytes blocks [0] windows []

kbytes_def paddedBytes of_chunks 2 3 [0x2211, 0x4433]

/-- error: kbytes_literal: chunk 1 exceeds its 1 logical bytes -/
#guard_msgs in
kbytes_literal padded of_kbytes paddedBytes blocks [] windows []

/-- error: kbytes_literal: `Silmaril.Data.KBytesLiteral.Examples.Other.sample` must be a kbytes_def source with an eq_ofChunks theorem -/
#guard_msgs (whitespace := lax) in
kbytes_literal wrapped of_kbytes sample blocks [] windows []

end Other
end Silmaril.Data.KBytesLiteral.Examples
