module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Validate.Thms

@[expose] public section

/-! # T5 against the certified Core validator, on the common profile

The **common profile** is the set of target modules that the T7 bridge projects to Core:
`Bridge.toCoreModule t = .ok (c, l)`. These are Core 3.0 + SIMD modules: no post-3.0
proposal and no hints, and every index and alignment within range. Only on this profile
are the two validators comparable:
- T5's `checkModule t (cd := false)`. Custom descriptors are off because the profile has
  none, and upstream switches cast typing with the flag (`Ctx.castOk`);
- the certified `Validation.validate? c`, through `Bridge.validateCore?`.

`coreDiff t` puts each module in exactly one class:

* `excluded r`: off the profile. The bridge gives the reason `r`. No comparison is made
  and nothing is claimed.
* `unsupported msg`: on the profile, but T5 answers `outOfScope`. Not compared.
* `agreeValid` / `agreeInvalid`: on the profile, and both validators answer the same.
* `disagree t5 core`: on the profile, and the answers differ. This is a defect on one
  side.

What is proved (`CoreDiff.Thms`) is what each class means. Agreement itself is
**checked**, on the fixtures of `CoreDiffTests`, not proved: no theorem states that
`checkModule` and `validate?` coincide, even on the profile.
-/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

inductive DiffClass where
  | excluded (r : Bridge.NonRep)
  | unsupported (msg : String)
  | agreeValid
  | agreeInvalid
  | disagree (t5 core : Bool)
  deriving Repr, DecidableEq, Inhabited

/-- Compare T5's verdict with the certified validator's acceptance. -/
def compareCore : ModVerdict → Bool → DiffClass
  | .outOfScope msg, _ => .unsupported msg
  | .ok, true => .agreeValid
  | .invalid _, false => .agreeInvalid
  | .ok, false => .disagree true false
  | .invalid _, true => .disagree false true

/-- Classify a target module. -/
def coreDiff (t : Target.Module) : DiffClass :=
  match Bridge.toCoreModule t with
  | .error r => .excluded r
  | .ok (c, _) => compareCore (checkModule t false) (Validation.validate? c).isSome

/-- A short name for each class, for tallies. -/
def DiffClass.tag : DiffClass → String
  | .excluded _ => "excluded"
  | .unsupported _ => "unsupported"
  | .agreeValid => "agreeValid"
  | .agreeInvalid => "agreeInvalid"
  | .disagree _ _ => "disagree"

end Silmaril.Wasm.Wax.Full.Validate
