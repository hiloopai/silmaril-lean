module

import Silmaril.Logic.Smt.Exchange.Thms
meta import Silmaril.Logic.Smt.Exchange.Defs

namespace Silmaril.Logic.Smt.Exchange.Tests

private def intEq : Term := .app .eq (.ofList [.var "w1", .app .sub (.ofList [.int 7])])
private def script : Script := ⟨[.declare "w1" .int, .declare "cell_0" .bool,
  .assert intEq, .assert (.var "cell_0"), .checkSat]⟩
private def parse (s : String) := decode script s.toUTF8.data.toList

#guard Id.run do
  let some bare := emit script | return false
  let some wire := request script true | return false
  let some model := parse "sat ((cell_0 true) (w1 (- 7)))" | return false
  return Script.ofBytes? bare == some script &&
    Script.ofBytes? wire == some (requestScript script true) && model.model "w1" == .int (-7)

#guard (request ⟨[.declare "true" .int, .checkSat]⟩ true).isNone &&
  (emit ⟨[.declare "w1" (.bv 8), .checkSat]⟩).isNone &&
  (emit ⟨[.assert (.var "cell_0"), .checkSat]⟩).isNone &&
  (emit ⟨[.declare "w1" .int, .assert (.var "w1"), .checkSat]⟩).isNone &&
  (emit ⟨[.checkSat, .assert (.bool true)]⟩).isNone

-- The legacy reader sorts using the whole declaration list. The exchange
-- adapter refuses to serialize this accepted AST with an out-of-scope use.
#guard Id.run do
  let some late := Script.parse? "(assert (= w1 7)) (declare-const w1 Int) (check-sat)" | return false
  return late.wellSorted && !ordered late && (emit late).isNone && (request late true).isNone &&
    (request late false).isNone

-- The legacy reader may interpret a signed atom as a variable. The only
-- negative numeral syntax emitted for this fragment is unary minus.
#guard Id.run do
  let some signedName := Script.parse? "(declare-const -7 Int) (assert (= -7 0)) (check-sat)" | return false
  return signedName.wellSorted && ordered signedName && (emit signedName).isNone && (request signedName true).isNone

#guard ["unsat", "unknown", "sat ((cell_0 true))", "sat ((cell_0 true) (cell_0 true))",
    "sat ((w1 (- 7)) (cell_0 true) (w2 2))", "sat ((w1 (- 7)) (other_0 true))",
    "sat ((w1 -7) (cell_0 true))", "sat ((w1 false) (cell_0 true))", "sat ((w1 (- 8)) (cell_0 true))", "sat ((w1 (- 7)) (cell_0 false))",
    "sat ((w1 (- 7)) (cell_0 true)) (error bad)"].all (fun s => (parse s).isNone)

#guard reportsUnsat "unsat\n".toUTF8.data.toList && !reportsUnsat "unsat (error bad)".toUTF8.data.toList

end Silmaril.Logic.Smt.Exchange.Tests
