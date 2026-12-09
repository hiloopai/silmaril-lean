module

import Silmaril.Machine.Ghidra.Varint.CodecOracle.Thms
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

namespace Silmaril.Machine.Ghidra.Varint.CodecOracle

set_option maxRecDepth 8192

-- Mutations are local terms. No new fixture is emitted.
private theorem branch_changed : checks (image.set 206 0) 192 put2.rows = false := by decide
private theorem missing_ret : checks image 272 get2.rows.dropLast = false := by decide
private theorem missing_slot :
    linked { witness with bytes := witness.bytes.setIfInBounds 79 none } = false := by decide
private theorem stack_write : transfer witness [⟨.write, 72, 0⟩] = none := by decide
private theorem reversed_word :
    transfer witness (scatter .write 32 8 129).reverse = none := by decide
private theorem unreadable :
    (select .get { witness with bytes := witness.bytes.setIfInBounds 17 none }).isNone := by decide
private theorem continuation :
    (select .get { witness with bytes := witness.bytes.setIfInBounds 17 (some 128) }).isNone := by decide
private theorem long_put : (select (.put 16384) witness).isNone := by decide

-- A shorter p-code image cannot become the admitted candidate.
private theorem missing_packet (out : List Codec.Instr) : Codec.decode Codec.code.tail ≠ .ok out := by
  intro h
  have size := congrArg List.length (Codec.decode_iff.mp h).1
  change 193 = 194 at size
  contradiction

-- A legal overlong pair consumes two bytes and stores zero.
private theorem overlong :
    (invoke .get witness).map (fun (n, s) => (n, s.events.back?)) =
      some (2, some ⟨.store, .result, 32, 8, 0⟩) := by decide

#print axioms fetch
#print axioms linkage
#print axioms put_two
#print axioms get_two
#print axioms retirement
#print axioms checked_candidate
#print axioms call_iff
#print axioms completed
#print axioms frame
#print axioms short_order
#print axioms roundtrip
#print axioms strict_pair

end Silmaril.Machine.Ghidra.Varint.CodecOracle

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (name, _) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      let mod := env.header.moduleNames[idx.toNat]!
      unless (`Silmaril.Machine.Ghidra.Varint.CodecOracle).isPrefixOf mod ||
          (`Silmaril.Proofs.Machine.Ghidra.Varint.CodecOracle).isPrefixOf mod do continue
    for ax in (← collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    count := count + 1
  if count == 0 then throwError "No codec oracle declarations audited"
  logInfo m!"Audited {count} codec oracle declarations"
