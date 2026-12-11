module

public import Silmaril.Logic.Temporal.TLA.PassReference.Spec.Defs
public import Silmaril.Logic.Temporal.TLA.PassReference.Fairness.Defs
public import Silmaril.Logic.Temporal.TLA.PassReference.FairClauses.Defs
public import Silmaril.Logic.Temporal.TLA.PassReference.FairCall.Defs
public import Silmaril.Logic.Temporal.TLA.PassReference.FairApply.Defs
public import Silmaril.Logic.Temporal.TLA.PassReference.SpecApply.Defs
public import Silmaril.Logic.Temporal.TLA.PassReference.SpecCallFair.Defs
public import Silmaril.Logic.Temporal.TLA.DataElab.IntegerSource.Defs

/-!
# Certified safety formulas of pinned Quint exports

A Quint 0.34.0 export for Apalache 0.62.4 starts with

```
EXTENDS Integers, Sequences, FiniteSets, TLC, Apalache, Variants
```

and writes each assignment as `x' := e`. `lowerSafetyCertified` resolves such
a module against the library registry below and runs the unchanged
`lowerSpecCertified` on a selected `Spec == Init /\ [][Next]_e`.

* `Apalache` is the one-unit excerpt `__x := __e == __x = __e`, the first
  unit of the pinned `src/tla/Apalache.tla`, at the reserved `apalacheId`. The
  compiled lowering expands a `:=` call through this parsed body, so it emits
  the same term as `=`. The certificate admits `:=` only at
  `apalacheAssign`, and reads it as `=`.
* `Integers` is the pinned TLA+ integer signature of `IntegerSource`, with its
  level summaries. Its operators are not admitted: an export that uses
  arithmetic is lowered as before and gets no certificate.
* `Sequences`, `FiniteSets`, `TLC` and `Variants` are empty signatures. An
  export that uses one of their names fails to resolve.

`lowerFairCertified` does the same with `PassReference.lowerFairCertified` on
a selected `Fair == Safe /\ WF_e(A)` or `Safe /\ SF_e(A)`, and
`lowerFairClausesCertified` with `PassReference.lowerFairClausesCertified` on a
selected left-nested `Fair == Safe /\ F₁ /\ … /\ Fₙ`, and
`lowerFairBulletsCertified` with `PassReference.lowerFairBulletsCertified` on a
selected bulleted `Fair == /\ Safe /\ F₁ … /\ Fₙ`.
`lowerFairCallsCertified` and `lowerFairCallBulletsCertified` do the same with
the `FairCall` entry points, whose clauses may fairness-constrain a call
`A(t)` of a unary definition. `lowerFairApplyCertified` and
`lowerFairApplyBulletsCertified` do the same with the `FairApply` entry points,
whose calls `A(t₁, …, tₙ)` may have several state-level actuals.
`lowerSpecApplyCertified` does the same as `lowerSafetyCertified` with the
`SpecApply` entry point, whose `Init` and `Next` bodies may call first-order
definitions directly, and `lowerSpecCallCertified` with the `SpecCallInput`
entry point, whose `Init` and `Next` may themselves be direct calls.
`lowerSpecCallFairCertified` and `lowerSpecCallFairBulletsCertified` run the
`SpecCallFairInput` entry points: the same operands with `WF`/`SF` clauses in
one definition.

The parser is not part of this file: callers pass a parsed module. See
`docs/projects/logic/tla-pass-reference.md#quint-safety-exports`.
-/

@[expose] public section

namespace Silmaril.Logic.Temporal.TLA.PassReference.Quint

open Resolution DataElab

/-- The excerpt of the pinned `Apalache` module: its first unit,
`__x := __e == __x = __e`, at `apalacheAssign`. -/
def apalacheModule : Surface.Module :=
  let ref (name : String) : Surface.Expr := .ref (.operator (.ident name)) [] []
  ⟨"Apalache", [], [.definition (.operator .ordinary (.infix "__x" (.symbol ":=") "__e")
    (.infix (.symbol "=") (ref "__x") (ref "__e")))]⟩

/-- An empty signature for a library whose names the certified slice does not use. -/
def emptyLibraryId (name : String) : ModuleId := "tla-quint/empty/" ++ name

/-- The six `EXTENDS` names of a Quint export, linked to their registry identities. -/
def imports : ImportMap :=
  [("Integers", IntegerSource.integersId), ("Sequences", emptyLibraryId "Sequences"),
    ("FiniteSets", emptyLibraryId "FiniteSets"), ("TLC", emptyLibraryId "TLC"),
    ("Apalache", apalacheId), ("Variants", emptyLibraryId "Variants")]

/-- The library registry: the Apalache excerpt, the pinned integer signatures
and four empty signatures. -/
def libraries : Registry :=
  [(apalacheId, .parsed apalacheModule [])] ++ IntegerSource.inputs ++
    (["Sequences", "FiniteSets", "TLC", "Variants"].map fun name =>
      (emptyLibraryId name, .signature name [] []))

/-- A parsed export at `root`, with the library registry. -/
def registry (root : ModuleId) (module : Surface.Module) : Registry :=
  (root, .parsed module imports) :: libraries

inductive Diagnostic where
  | resolve (cause : Resolution.Diagnostic)
  | lower (cause : DataElab.Temporal.Diagnostic)

/-- Resolve a parsed export with `.levelSyntax`, then run `lowerSpecCertified`
on its unit `unit`, with the integer level summaries. The compiled formula and
its diagnostics are those of `DataElab.Temporal.lowerFormula`. -/
def lowerSafetyCertified (signature : ExternalSignature) (root : ModuleId) (module : Surface.Module)
    (unit : Nat) :
    Except Diagnostic ((checked : CheckedRegistry) × DataElab.Temporal.CheckedFormula signature ×
      Option (CertifiedSpec checked signature (.declared ⟨root, [.unit unit]⟩))) := do
  let checked ← (resolveWith .levelSyntax (registry root module) root).mapError .resolve
  let (formula, certificate) ← (lowerSpecCertified checked (IntegerSource.levels checked) signature 64
    (.declared ⟨root, [.unit unit]⟩)).mapError .lower
  return ⟨checked, formula, certificate⟩

/-- Resolve a parsed export as `lowerSafetyCertified` does, then run
`PassReference.lowerFairCertified` on its unit `unit`. The compiled formula and
its diagnostics are those of `DataElab.Temporal.lowerFormula`. -/
def lowerFairCertified (signature : ExternalSignature) (root : ModuleId) (module : Surface.Module)
    (unit : Nat) :
    Except Diagnostic ((checked : CheckedRegistry) × DataElab.Temporal.CheckedFormula signature ×
      Option (CertifiedFair checked signature (.declared ⟨root, [.unit unit]⟩))) := do
  let checked ← (resolveWith .levelSyntax (registry root module) root).mapError .resolve
  let (formula, certificate) ← (PassReference.lowerFairCertified checked (IntegerSource.levels checked)
    signature 64 (.declared ⟨root, [.unit unit]⟩)).mapError .lower
  return ⟨checked, formula, certificate⟩

/-- Resolve a parsed export as `lowerSafetyCertified` does, then run
`PassReference.lowerFairClausesCertified` on its unit `unit`. The compiled
formula and its diagnostics are those of `DataElab.Temporal.lowerFormula`. -/
def lowerFairClausesCertified (signature : ExternalSignature) (root : ModuleId) (module : Surface.Module)
    (unit : Nat) :
    Except Diagnostic ((checked : CheckedRegistry) × DataElab.Temporal.CheckedFormula signature ×
      Option (CertifiedFairClauses checked signature (.declared ⟨root, [.unit unit]⟩))) := do
  let checked ← (resolveWith .levelSyntax (registry root module) root).mapError .resolve
  let (formula, certificate) ← (PassReference.lowerFairClausesCertified checked (IntegerSource.levels checked)
    signature 64 (.declared ⟨root, [.unit unit]⟩)).mapError .lower
  return ⟨checked, formula, certificate⟩

/-- Resolve a parsed export as `lowerSafetyCertified` does, then run
`PassReference.lowerFairBulletsCertified` on its unit `unit`. The compiled
formula and its diagnostics are those of `DataElab.Temporal.lowerFormula`. -/
def lowerFairBulletsCertified (signature : ExternalSignature) (root : ModuleId) (module : Surface.Module)
    (unit : Nat) :
    Except Diagnostic ((checked : CheckedRegistry) × DataElab.Temporal.CheckedFormula signature ×
      Option (CertifiedFairBullets checked signature (.declared ⟨root, [.unit unit]⟩))) := do
  let checked ← (resolveWith .levelSyntax (registry root module) root).mapError .resolve
  let (formula, certificate) ← (PassReference.lowerFairBulletsCertified checked (IntegerSource.levels checked)
    signature 64 (.declared ⟨root, [.unit unit]⟩)).mapError .lower
  return ⟨checked, formula, certificate⟩

/-- Resolve a parsed export as `lowerSafetyCertified` does, then run
`PassReference.lowerFairCallsCertified` on its unit `unit`. The compiled
formula and its diagnostics are those of `DataElab.Temporal.lowerFormula`. -/
def lowerFairCallsCertified (signature : ExternalSignature) (root : ModuleId) (module : Surface.Module)
    (unit : Nat) :
    Except Diagnostic ((checked : CheckedRegistry) × DataElab.Temporal.CheckedFormula signature ×
      Option (CertifiedFairCalls checked signature (.declared ⟨root, [.unit unit]⟩))) := do
  let checked ← (resolveWith .levelSyntax (registry root module) root).mapError .resolve
  let (formula, certificate) ← (PassReference.lowerFairCallsCertified checked (IntegerSource.levels checked)
    signature 64 (.declared ⟨root, [.unit unit]⟩)).mapError .lower
  return ⟨checked, formula, certificate⟩

/-- Resolve a parsed export as `lowerSafetyCertified` does, then run
`PassReference.lowerFairCallBulletsCertified` on its unit `unit`. The compiled
formula and its diagnostics are those of `DataElab.Temporal.lowerFormula`. -/
def lowerFairCallBulletsCertified (signature : ExternalSignature) (root : ModuleId) (module : Surface.Module)
    (unit : Nat) :
    Except Diagnostic ((checked : CheckedRegistry) × DataElab.Temporal.CheckedFormula signature ×
      Option (CertifiedFairCallBullets checked signature (.declared ⟨root, [.unit unit]⟩))) := do
  let checked ← (resolveWith .levelSyntax (registry root module) root).mapError .resolve
  let (formula, certificate) ← (PassReference.lowerFairCallBulletsCertified checked
    (IntegerSource.levels checked) signature 64 (.declared ⟨root, [.unit unit]⟩)).mapError .lower
  return ⟨checked, formula, certificate⟩

/-- Resolve a parsed export as `lowerSafetyCertified` does, then run
`PassReference.lowerFairApplyCertified` on its unit `unit`. The compiled
formula and its diagnostics are those of `DataElab.Temporal.lowerFormula`. -/
def lowerFairApplyCertified (signature : ExternalSignature) (root : ModuleId) (module : Surface.Module)
    (unit : Nat) :
    Except Diagnostic ((checked : CheckedRegistry) × DataElab.Temporal.CheckedFormula signature ×
      Option (CertifiedFairApply checked signature (.declared ⟨root, [.unit unit]⟩))) := do
  let checked ← (resolveWith .levelSyntax (registry root module) root).mapError .resolve
  let (formula, certificate) ← (PassReference.lowerFairApplyCertified checked (IntegerSource.levels checked)
    signature 64 (.declared ⟨root, [.unit unit]⟩)).mapError .lower
  return ⟨checked, formula, certificate⟩

/-- Resolve a parsed export as `lowerSafetyCertified` does, then run
`PassReference.lowerFairApplyBulletsCertified` on its unit `unit`. The compiled
formula and its diagnostics are those of `DataElab.Temporal.lowerFormula`. -/
def lowerFairApplyBulletsCertified (signature : ExternalSignature) (root : ModuleId) (module : Surface.Module)
    (unit : Nat) :
    Except Diagnostic ((checked : CheckedRegistry) × DataElab.Temporal.CheckedFormula signature ×
      Option (CertifiedFairApplyBullets checked signature (.declared ⟨root, [.unit unit]⟩))) := do
  let checked ← (resolveWith .levelSyntax (registry root module) root).mapError .resolve
  let (formula, certificate) ← (PassReference.lowerFairApplyBulletsCertified checked
    (IntegerSource.levels checked) signature 64 (.declared ⟨root, [.unit unit]⟩)).mapError .lower
  return ⟨checked, formula, certificate⟩

/-- Resolve a parsed export as `lowerSafetyCertified` does, then run
`PassReference.lowerSpecApplyCertified` on its unit `unit`. The compiled
formula and its diagnostics are those of `DataElab.Temporal.lowerFormula`. -/
def lowerSpecApplyCertified (signature : ExternalSignature) (root : ModuleId) (module : Surface.Module)
    (unit : Nat) :
    Except Diagnostic ((checked : CheckedRegistry) × DataElab.Temporal.CheckedFormula signature ×
      Option (CertifiedSpecApply checked signature (.declared ⟨root, [.unit unit]⟩))) := do
  let checked ← (resolveWith .levelSyntax (registry root module) root).mapError .resolve
  let (formula, certificate) ← (PassReference.lowerSpecApplyCertified checked (IntegerSource.levels checked)
    signature 64 (.declared ⟨root, [.unit unit]⟩)).mapError .lower
  return ⟨checked, formula, certificate⟩

/-- Resolve a parsed module as `lowerSafetyCertified` does, then run
`PassReference.lowerSpecCallCertified` on its unit `unit`. The compiled
formula and its diagnostics are those of `DataElab.Temporal.lowerFormula`. -/
def lowerSpecCallCertified (signature : ExternalSignature) (root : ModuleId) (module : Surface.Module)
    (unit : Nat) :
    Except Diagnostic ((checked : CheckedRegistry) × DataElab.Temporal.CheckedFormula signature ×
      Option (CertifiedSpecCall checked signature (.declared ⟨root, [.unit unit]⟩))) := do
  let checked ← (resolveWith .levelSyntax (registry root module) root).mapError .resolve
  let (formula, certificate) ← (PassReference.lowerSpecCallCertified checked (IntegerSource.levels checked)
    signature 64 (.declared ⟨root, [.unit unit]⟩)).mapError .lower
  return ⟨checked, formula, certificate⟩

/-- Resolve a parsed module as `lowerSafetyCertified` does, then run
`PassReference.lowerSpecCallFairCertified` on its unit `unit`. The compiled
formula and its diagnostics are those of `DataElab.Temporal.lowerFormula`. -/
def lowerSpecCallFairCertified (signature : ExternalSignature) (root : ModuleId) (module : Surface.Module)
    (unit : Nat) :
    Except Diagnostic ((checked : CheckedRegistry) × DataElab.Temporal.CheckedFormula signature ×
      Option (CertifiedSpecCallFair checked signature (.declared ⟨root, [.unit unit]⟩))) := do
  let checked ← (resolveWith .levelSyntax (registry root module) root).mapError .resolve
  let (formula, certificate) ← (PassReference.lowerSpecCallFairCertified checked (IntegerSource.levels checked)
    signature 64 (.declared ⟨root, [.unit unit]⟩)).mapError .lower
  return ⟨checked, formula, certificate⟩

/-- Resolve a parsed module as `lowerSafetyCertified` does, then run
`PassReference.lowerSpecCallFairBulletsCertified` on its unit `unit`. The
compiled formula and its diagnostics are those of `DataElab.Temporal.lowerFormula`. -/
def lowerSpecCallFairBulletsCertified (signature : ExternalSignature) (root : ModuleId)
    (module : Surface.Module) (unit : Nat) :
    Except Diagnostic ((checked : CheckedRegistry) × DataElab.Temporal.CheckedFormula signature ×
      Option (CertifiedSpecCallFairBullets checked signature (.declared ⟨root, [.unit unit]⟩))) := do
  let checked ← (resolveWith .levelSyntax (registry root module) root).mapError .resolve
  let (formula, certificate) ← (PassReference.lowerSpecCallFairBulletsCertified checked
    (IntegerSource.levels checked) signature 64 (.declared ⟨root, [.unit unit]⟩)).mapError .lower
  return ⟨checked, formula, certificate⟩

end Silmaril.Logic.Temporal.TLA.PassReference.Quint
