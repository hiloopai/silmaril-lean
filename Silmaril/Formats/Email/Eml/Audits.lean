module

import all Silmaril.Formats.Email
import all Silmaril.Formats.Email.Profile.Defs
import all Silmaril.Formats.Email.Profile.Syntax
import all Silmaril.Formats.Email.Profile.Thms
import all Silmaril.Formats.Email.Category.Defs
import all Silmaril.Formats.Email.Category.Dasl
import all Silmaril.Formats.Email.Category.Thms
import all Silmaril.Formats.Email.Category.Examples
import all Silmaril.Formats.Email.Eml.Defs
import all Silmaril.Formats.Email.Eml.Plain
import all Silmaril.Formats.Email.Eml.Display
import all Silmaril.Formats.Email.Eml.Projection
import all Silmaril.Formats.Email.Eml.Thms
import all Silmaril.Proofs.Formats.Email.Eml.Basic
import all Silmaril.Formats.Email.Eml.MimeExamples
import all Silmaril.Formats.Email.Eml.TransferExamples
import all Silmaril.Formats.Email.Eml.DisplayExamples
import all Silmaril.Formats.Email.Eml.Examples
import Silmaril.Formats.Email.IMF.FieldValues.Audits
import Silmaril.Formats.Email.IMF.I18n.Audits
import Silmaril.Formats.Email.IMF.Message.Audits
import Silmaril.Formats.Email.IMF.Wire.Audits
import Silmaril.Formats.Email.Mime.Transfer.Audits
import Silmaril.Formats.Email.Mime.Entity.Audits
import Silmaril.Formats.Email.Mime.EncodedWord.Audits
import Silmaril.Formats.Email.Schema.Audits
import Silmaril.Formats.Email.Dasl.Audits
import Silmaril.Formats.Email.CAS.Audits
import Silmaril.Formats.Email.Integration.Audits
import Lean

/-! Aggregate check of the whole email stack, including examples and proofs. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut used : NameSet := {}
  for (n, _) in env.constants do
    let some idx := env.getModuleIdxFor? n | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless (`Silmaril.Formats.Email).isPrefixOf owner ||
        (`Silmaril.Proofs.Formats.Email).isPrefixOf owner do continue
    for ax in ← collectAxioms n do
      unless permitted.contains ax do throwError "{n} transitively uses {ax}"
      used := used.insert ax
    count := count + 1
  if count == 0 then throwError "No email declarations found"
  logInfo m!"Audited {count} email declarations. Transitive axioms: {used.toList}"
