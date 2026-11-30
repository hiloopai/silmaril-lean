module

import Silmaril.Numeric.JoffeTimeOfDay.Thms
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Silmaril.Numeric.JoffeTimeOfDay

example : [0, 59, 60, 3599, 3600, 86399].all (fun t =>
    [traditional1, traditional2, traditional3, traditional1FP, neri, neriFP, neriOriginal,
      v1, v1FP, v2, v2Wide, v3, v3b, v3c, v3Wide, v3WideB, v4,
      consroe1, consroe2, consroeOriginal1, consroeOriginal2].all (fun f =>
        decide (f t = elapsed t))) = true := by decide

example : elapsed 86400 = ⟨24, 0, 0⟩ := by decide
example : localLabel 86399 = some (.nominal ⟨23, 59, 59⟩) := by decide
example : localLabel 86400 = some .extraSecond := by decide
example : localLabel 86401 = none := by decide

example : [leap0, leap1, leap2].all (fun f => decide (f 86400 = ⟨23, 59, 60⟩)) = true := by decide

example : v1 4294967295 = ⟨1193046, 28, 15⟩ := by decide
example : traditional1FP 2257198 = ⟨626, 59, 58⟩ := by decide
example : (traditional1FP 2257199).hour = 627 := by decide
example : v2 2255818 = ⟨626, 36, 58⟩ := by decide
example : v2 2255819 ≠ elapsed 2255819 := by decide
example : v3 2257198 = ⟨626, 59, 58⟩ := by decide
example : v4 115199 = ⟨31, 59, 59⟩ := by decide
example : v4 115200 ≠ elapsed 115200 := by decide
example : neriFP 97612918 = ⟨27114, 41, 58⟩ := by decide
example : neriFP 97612919 ≠ elapsed 97612919 := by decide

example : [consroe1, consroeOriginal1].all (fun f =>
    decide (f 1198378 = elapsed 1198378 ∧ f 1198379 ≠ elapsed 1198379)) = true := by decide
example : consroe2 41288398 = ⟨11468, 59, 58⟩ := by decide
example : consroe2 41288399 ≠ elapsed 41288399 := by decide
example : consroeOriginal2 6100858 = ⟨1694, 40, 58⟩ := by decide
example : consroeOriginal2 6100859 ≠ elapsed 6100859 := by decide

example : ms1 86399999 = ⟨⟨23, 59, 59⟩, 999⟩ := by decide
example : ms2 4294967295 = ⟨⟨1193, 2, 47⟩, 295⟩ := by decide

-- Five seconds already wraps the UInt32 residue product in ns2 and ns3.
example : [ns1, ns2, ns3, ns4, ns5, ns6].all (fun f =>
    decide (f 5000000001 = ⟨⟨0, 0, 5⟩, 1⟩ ∧
      f 86399999999999 = ⟨⟨23, 59, 59⟩, 999999999⟩)) = true := by decide
example : ns2 18446744073709551615 = ⟨⟨5124095, 34, 33⟩, 709551615⟩ := by decide

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless (`Silmaril.Numeric.JoffeTimeOfDay).isPrefixOf owner ||
        (`Silmaril.Proofs.Numeric.JoffeTimeOfDay).isPrefixOf owner do
      continue
    for axiomName in ← collectAxioms name do
      unless allowed.contains axiomName do
        throwError "{name} transitively uses {axiomName}"
    checked := checked + 1
  if checked == 0 then throwError "No time-of-day declarations audited"
  logInfo m!"Audited {checked} time-of-day declarations for transitive axioms"
