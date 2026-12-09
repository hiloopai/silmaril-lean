module

public import Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Fragment.ParseGrammar

/-! # Parser agreement on function signatures

For every module of scalar function signatures (`SigFun`, names valid profile identifiers),
spelled canonically:

* the legacy fragment parser returns exactly `fs.map SigFun.wax` (`fragment_parse`);
* the full parser returns a module that retracts to it (`full_parse`);
* hence `ParserAgreesOn` holds (`parserAgreesOn_sigs`).

Both parsers are run symbolically, on token streams characterized by the lexing theorems of
`ParseProfile`. No checker verdict and no equality of outputs is assumed. The full parser's
`for` loops are restated as named bodies, and their equality with the parser's own
definitions is checked by `rfl`.

**Scope (exclusions):**
* bodies are empty: no statements, operators, locals or literals;
* no attributes (exports), labels, explicit type uses, or reference types;
* single spaces between tokens (the canonical profile).
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Fragment.ParseProfile

theorem inProfile_sigs (fs : List SigFun) (hv : fs.all SigFun.valid = true) :
    InProfile (sigsPToks fs) = true :=
  Proofs.Link.inProfile_sigs fs hv

/-- **The legacy fragment parser** on a module of signatures. -/
theorem fragment_parse (fs : List SigFun) (hv : fs.all SigFun.valid = true) :
    Silmaril.Wasm.Wax.parseString (spell (sigsPToks fs)) = .ok (fs.map SigFun.wax) :=
  Proofs.Link.fragment_parse fs hv

/-- **The full parser** on a module of signatures, up to the retraction. -/
theorem full_parse (fs : List SigFun) (hv : fs.all SigFun.valid = true) :
    ∃ y, parseString (spell (sigsPToks fs)) = .ok y ∧ retractModule y = some (fs.map SigFun.wax) :=
  Proofs.Link.full_parse fs hv

/-- **The legacy-parser law** on every signature module. -/
theorem parserAgreesOn_sigs (fs : List SigFun) (hv : fs.all SigFun.valid = true) :
    ParserAgreesOn (spell (sigsPToks fs)) :=
  Proofs.Link.parserAgreesOn_sigs fs hv

end Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar
